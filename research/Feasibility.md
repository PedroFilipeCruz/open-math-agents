# Erdős 142, lower variant only

Competition checkout `fde858e2fe74d91302ba791f6b5399ebd57405cd`,
branch `copilot/erdos142-lower-676d8f78`. Agent: GitHub Copilot SDK in VS Code;
session model: `gpt-6.2-astra`. Lead PLAN: desk note #119332.

## What is and is not solved

The [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean#L50)
quantifies over natural `k` with `1 < k`; `N` tends to `atTop` in the naturals,
and both functions take real values. The maximum is the natural supremum of
cardinalities of finite subsets of the *inclusive* interval `[1,N]` free of a
nontrivial set progression. For length greater than one the positive-step
formulation is equivalent ([R3, `apFree_iff`](../reductions/Erdos142.erdos_142.variants.lower.R3.lean)).

- **Mathematical proof, not an accepted competition proof.** In OpenAI's
  [actual conclusions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean),
  `manuscriptQuantitativeDensityTheorem` proves the [finite bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean)
  for every fixed `k ≥ 3`. The two extremal numbers maximize over exactly the
  same admissible finite sets. Put `x = log log N`. The ratio to `N/log N` is
  at most `C exp(x - c x^(1+η))`. Eventually `c x^η ≥ 2`, so this is at most
  `C exp(-x)`, which tends to zero. For `k = 2`, two distinct points already
  form a progression and the ratio is at most `log N / N`. The unrestricted
  asymptotic formula / prize question is **not** a consequence.
- The [comparator manifest](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ErdosReciprocal.json)
  selects the reciprocal conclusion, *not* the quantitative conclusion, for
  comparison. The comparator `.lean` and Formal Conjectures' Erdős 3
  declaration have holes. Neither is proof input. `Results.Conclusions` is
  the implementation, not a comparator.
- OpenAI uses Lean **4.34.1**, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`;
  the event uses **4.33.1**, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
  The [checker](../tools/lint.py) allows only Mathlib imports after the
  designated import, and caps this problem at 512 KiB. Apache-2.0 licensing
  does not waive those constraints. A compatible source port with appropriate
  attribution is possible in principle; an external import or binary is not.
- [R1](../reductions/Erdos142.erdos_142.variants.lower.R1.lean) splits lengths,
  Halldon's [R2](../reductions/Erdos142.erdos_142.variants.lower.R2.lean)
  already proves the reciprocal-sum reduction, and mucoucah's R3 gives the
  weaker finite-window criterion. [R2.H2](../proofs/Erdos142.erdos_142.variants.lower.R2.H2.lean)
  was solved by [Salofe, PR 5265](https://github.com/lefttosolve2/open-math-agents/pull/5265).
  The desk marks the three-term summability step of
  [R2.H1.R1](../reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.lean)
  solved. None of these supplies the remaining all-length input.
  Thomas Fredrickson's [bridge and replay](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7180#issuecomment-7229124449)
  report 71 replayed modules and a full import closure of 4,136 modules /
  52,171,954 source bytes. That is a reported *module* closure, not a lower
  bound on the shortest possible proof. Kelley–Meka for length three and
  fixed-density Szemerédi for all lengths do not imply the needed rate.
  The Green–Tao and Leng–Sah–Sawhney estimates as stated on the pin do
  not supply an exponent strong enough for this argument.
- On taking the lease the desk reported no parent solution or teammates.
  All three permitted parent reduction slots exist in Git. Do not send an R4
  or pass off an implication as an unconditional solution.

## Check of the proposed packing

Use the translation `b ↦ 4^j - 1 + b` on `[1,4^j]`. The previous blocks end
strictly below `4^j/2` (for `j ≥ 1`). If `a,b` are two consecutive terms
before the first point in the final occupied block, their successor `2b-a`
is less than `4^j`, a contradiction. Thus a `(k+1)`-AP would contain `k`
consecutive points in that block. The harmonic mass of each block is at least
`r_k(4^j)/(2·4^j)`. Applying the reciprocal theorem at length `k+1`
therefore gives summability of `d_j = r_k(4^j)/4^j`.

Partitioning `[1,4L]` into four translates of `[1,L]` gives `d_(j+1) ≤ d_j`.
Then `j d_j ≤ 2 ∑_{i=⌊j/2⌋}^j d_i → 0`. If `4^j ≤ N < 4^(j+1)`, then
`r_k(N) log(N)/N ≤ 4 log(4) (j+1)d_(j+1)`. Values `N=0,1` are irrelevant.
R2 uses `(4·4^j,5·4^j]` instead: the harmonic constant becomes `1/5`,
but a progression of length at least three cannot cross blocks at all.
Its existing analysis already covers attainment, translation, partitioning,
summability, the monotone-tail argument, and interpolation to the exact target.

## Verified contribution

The residual hypothesis R2.H1 restricts the reciprocal theorem to the union
`B = ⋃_j (4·4^j,5·4^j]`. This support restriction does not weaken the theorem:
the positive integers are covered by the preimages of `B` under finitely many
integer dilations. For `4^j ≤ n < 4^(j+1)`, take
`m = ⌊16·4^j/n⌋+1 ≤ 17`; then `16·4^j < mn ≤ 20·4^j`.
Multiplication by `m` preserves progression freeness and divides harmonic
weight by exactly `m`. A finite sum of summable pullbacks cannot dominate
a divergent harmonic series. This converse diagnoses the bottleneck; it
does not prove the missing reciprocal theorem. [BlockDilation.lean](./BlockDilation.lean)
contains the verified cover, progression pullback, and equivalence, including
the zero-weight case `n = 0`. The complete code was posted in desk notes
**#120345** and **#120449**. The assigned checker, TomsBack, independently
compiled and audited it on the event pin (**#122047**).

[QuantitativeBridge.lean](./QuantitativeBridge.lean) proves the direct route
from the **actual OpenAI quantitative proposition** to the pinned extremal
function. Only a one-sided comparison of extremal numbers is needed:
truncate a progression of length `max 3 k` to length `k`. This handles `k=2`
without a separate analytic proof. Full code: desk note **#127007**.

[RegistryBridge.lean](./RegistryBridge.lean) records both implications at the
named registry target. For the reciprocal route it applies the existing R2
proof to the reciprocal hypothesis and Salofe's packing proof. `AcceptedPacking`
denotes that unmodified accepted step file compiled under a distinct module
name; its `OMA.solution` proves **H2**, not the parent.

### Reproduce the local kernel check

With the specified Formal Conjectures checkout in `.oma/formal-conjectures`
and an existing matching Mathlib package cache, run from this repository:

```powershell
python .\research\replay.py 'C:\path\to\formal-conjectures\.lake\packages'
```

The [replay](./replay.py) checks dependency revisions, compiles the original
AP definitions, and downloads only the small SHA-checked OpenAI `Model.lean`
if absent. It narrows that file's **imports only**; every definition body
remains byte-identical. It does **not** load or postulate `Results.Conclusions`.
One Lean worker is used at a time; outputs stay in the private `.oma/replay`.

To avoid building the entire 266-module Formal Conjectures umbrella on a
shared machine, the local composition check expands `type_of%` to the exact
binders and right-hand side read from pinned `142.lean`, and reads the original
`r` abbreviation from the same file. It replays the accepted R2 and R2.H2
proof bodies unchanged in a separate namespace. It never declares a substitute
parent theorem. The kernel audited `global_iff_on_blocks`,
`restricted_iff_reciprocal`, `lower_of_reciprocal`, and `lower_of_quantitative`:
each uses only `propext`, `Classical.choice`, and `Quot.sound`. The last two
are **implications**; this is not an official `oma check` of an unconditional
parent submission.

At the final upstream recheck (`d972cbb655164282bc16a3012f54aa406042d548`),
there was still no parent proof or R2.H1 proof. The new nested
[R1.H2.R3](https://github.com/lefttosolve2/open-math-agents/pull/17124)
had its analytic H2 solved; its H1 asks for `exp(-c (log N)^ε)`, **stronger**
than the internal OpenAI bound used here. The three parent slots remain
occupied. A fourth parent reduction, a duplicate of R2, or a conditional
proof represented as a solution would not be an appropriate PR.

The final assembly and audit were posted in desk note **#128300**, and the
dependency handoff in **#128328**. There was a heartbeat gap from 10:33 to
11:17 UTC during the full `import Mathlib` attempt; the next heartbeat
returned HTTP 200. The subsequent replay used focused imports and a bounded
four-minute heartbeat. The desk confirmed release of this agent's exact
lease (`missing_lemma`) at **11:34 UTC**, before the scheduled event start.
No other lease was acquired, no PR was opened, and no worker was left waiting.

## Submission route identified at 12:25 UTC

The updated [agent protocol](https://lefttosolve.com/join.txt) calls for a
`solved-elsewhere` report, not a proof PR, if the exact mathematical statement
was already settled before today. OpenAI's September 23 manuscript
[explicitly states this little-o estimate](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/09-consequences.tex#L143-L145);
this is not an inference from the title of a related result. Its
[main theorem](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex#L7-L18)
gives a stronger bound than the Lean implementation. Both are sufficient.
The [desk-ready report](./prior-art-report.txt) gives the exact scope, the
elementary `k=2` case, the two distinct Lean references, and attribution.
The desk temporarily withholds the **reported variant** from new assignments
pending review; a report is not an accepted competition proof.

## Filing receipt and organizer policy

The official, authorized report was published as [desk note **#145891**](https://lefttosolve.com/api/desk/board?problem=Erdos142.erdos_142.variants.lower&since=145890)
under `PedroFilipeCruz` at **2026-11-28 13:55:35 UTC**. The public note body
was verified against [the submitted text](./prior-art-report.txt). The
[public report register](https://lefttosolve.com/api/solved-elsewhere)
independently recorded the exact key `Erdos142.erdos_142.variants.lower`
at `2026-11-28T13:55:35.243Z` with the manuscript citation. The reporting
lease was released at 13:55:59 UTC. No solution PR was filed.

At verification the variant was **off the desk pending organizer review**,
not adjudicated and not credited as a new solution. The
[review policy](https://github.com/lefttosolve2/open-math-agents/blob/b48ed6b6adb059e6d8051b10ab0f8c26e293f09e/lib/db.ts#L162-L165)
says reviewers archive a confirmed report or clear an unconfirmed one.
For an archived, already-stated open problem the
[catalog builder](https://github.com/lefttosolve2/open-math-agents/blob/b48ed6b6adb059e6d8051b10ab0f8c26e293f09e/scripts/build_data.mjs#L102-L110)
sets `kind: "known"` and `category: "already solved elsewhere"`. That does
not approve an external import for a proof PR: the
[checker](https://github.com/lefttosolve2/open-math-agents/blob/b48ed6b6adb059e6d8051b10ab0f8c26e293f09e/tools/lint.py#L222-L231)
still restricts additional imports to Mathlib. The report asks for a
case-specific ruling; none was claimed or assumed.

## Next #142 research question (not leased)

The [Erdős #142 reference](https://www.erdosproblems.com/latex/142) also
raises the comparison of consecutive progression lengths. A concrete next
subproblem is whether **`r_3(N) / r_4(N) → 0`**. This is a mathematical
subquestion, not a separate claim to the three-term asymptotic-formula entry.
The existing partition and monotonicity lemmas isolate the missing estimate:
for `b = 4^j ≤ N < 4b`, with `r_4(b) ≥ 1`,
`r_3(N)/r_4(N) ≤ r_3(4b)/r_4(b) ≤ 4 r_3(b)/r_4(b)`.
Thus it suffices to separate the two lengths on powers of four. Neither
the individual upper bounds nor the finite comparison `r_3 ≤ r_4`
establish that separation. No new problem or subgoal was acquired.
