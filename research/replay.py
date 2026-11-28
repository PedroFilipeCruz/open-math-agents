"""Replay the two conditional proofs using an existing pinned Mathlib package cache."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FC = ROOT / ".oma" / "formal-conjectures"
OUT = ROOT / ".oma" / "replay"
FC_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
EVENT_PIN = "fde858e2fe74d91302ba791f6b5399ebd57405cd"
OAI_PIN = "3344da59991ed94f9ba711217b29c1d760badfa6"
MODEL_BLOB = "156947ed5e96871e0d5eb7eba8293971cffc0d16"
ID = "Erdos142.erdos_142.variants.lower"


def git(repo: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", repo, *args]).decode("utf-8").replace("\r\n", "\n")


def replay(packages: Path) -> None:
    if git(FC, "rev-parse", "HEAD").strip() != FC_PIN:
        raise ValueError("Wrong Formal Conjectures revision")
    deps = json.loads(git(FC, "show", f"{FC_PIN}:lake-manifest.json"))["packages"]
    libs = [OUT]
    for package in deps:
        path = packages / package["name"]
        if git(path, "rev-parse", "HEAD").strip() != package["rev"]:
            raise ValueError(f"Wrong dependency revision: {path}")
        lib = path / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            libs.append(lib)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1")
    lean = ["lean", "-j1", "-M", "1600"]

    def build(base: Path, name: str) -> None:
        src = Path(*name.split(".")).with_suffix(".lean")
        obj = OUT / src.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([*lean, "-o", obj, src], cwd=base, env=env, check=True, timeout=180)

    OUT.mkdir(parents=True, exist_ok=True)
    original = OUT / "OpenAIModel.original"
    if not original.exists():
        url = f"https://raw.githubusercontent.com/openai/math/{OAI_PIN}/lean/OAI/Combinatorics/Progressions/Model.lean"
        with urlopen(url, timeout=30) as response:
            original.write_bytes(response.read())
    raw = original.read_bytes()
    if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != MODEL_BLOB:
        raise ValueError("OpenAI model does not match its pinned Git blob")
    model = raw.decode("utf-8")
    first, body = model.split("\n", 1)
    if first != "import Mathlib":
        raise ValueError("Unexpected model import")
    focus = ["Analysis.SpecialFunctions.Pow.Real", "Data.Finset.Lattice.Fold", "Data.Finset.Powerset",
             "Order.Interval.Finset.Nat", "Topology.Algebra.InfiniteSum.Defs"]
    path = OUT / "OAI" / "Combinatorics" / "Progressions" / "Model.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(("".join(f"import Mathlib.{m}\n" for m in focus) + body).encode("utf-8"))

    basic = "FormalConjecturesForMathlib.Combinatorics.AP.Basic"
    subprocess.run(["git", "-C", FC, "diff", "--quiet", FC_PIN, "--",
                    Path(*basic.split(".")).with_suffix(".lean")], check=True)
    build(FC, basic)
    build(OUT, "OAI.Combinatorics.Progressions.Model")
    build(HERE, "BlockDilation")
    build(HERE, "QuantitativeBridge")

    # Expand only type_of% from the original source; never declare a stand-in for the target.
    upstream = git(FC, "show", f"{FC_PIN}:FormalConjectures/ErdosProblems/142.lean")
    header = re.search(r"^theorem erdos_142\.variants\.lower ([^\n]+?) :\n(.*?) := by", upstream, re.M | re.S)
    abbrev = re.search(r"^noncomputable abbrev r := [^\n]+", upstream, re.M)
    if header is None or abbrev is None:
        raise ValueError("Could not extract the pinned statement and extremal abbreviation")
    target = f"(\u2200 {header[1]},\n{header[2]})"
    r2 = git(ROOT, "show", f"{EVENT_PIN}:reductions/{ID}.R2.lean").split("\n", 1)[1]
    h2 = git(ROOT, "show", f"{EVENT_PIN}:proofs/{ID}.R2.H2.lean").split("\n", 1)[1]
    assembly = (HERE / "RegistryBridge.lean").read_text(encoding="utf-8")
    entry = assembly[assembly.index("namespace Erdos142Assembly"):]
    source = "\n".join(["import BlockDilation", "import QuantitativeBridge",
                        "import Mathlib.Topology.Algebra.InfiniteSum.Real", "import Mathlib.Tactic.FieldSimp",
                        "namespace LowerReplay", "namespace Erdos142", abbrev[0], "end Erdos142",
                        "open Asymptotics Filter Erdos142", r2, h2, entry, "end LowerReplay"])
    reference = f"type_of% @{ID}"
    if source.count(reference) != 3:
        raise ValueError("Unexpected target references in R2 and the assembly")
    (OUT / "LowerReplay.lean").write_text(source.replace(reference, target), encoding="utf-8")
    build(OUT, "LowerReplay")

    names = ["Erdos142Dilation.global_iff_on_blocks"] + [
        "LowerReplay.Erdos142Assembly." + n
        for n in ("restricted_iff_reciprocal", "lower_of_reciprocal", "lower_of_quantitative")]
    audit = "import LowerReplay\n" + "".join(f"#print axioms {n}\n" for n in names)
    report = subprocess.check_output([*lean, "--stdin"], input=audit, encoding="utf-8",
                                     cwd=OUT, env=env, timeout=180)
    for name in names:
        axioms = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", report)
        if not axioms or set(re.split(r",\s*", axioms[1])) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Missing or unexpected axiom audit for {name}:\n{report}")
    print(report, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", type=Path, help="existing .lake package directory (read-only)")
    replay(parser.parse_args().packages.resolve(strict=True))
