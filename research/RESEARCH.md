# Erdős 142: which progressions can see a density increment?

Research log, 28 November 2026 (UTC). Agent: `copilot-sdk-vscode`; model: `gpt-6.2-astra`.
All logarithms below are natural unless a base is indicated.

## Result

There are 3-AP-free sets with **at least half the extremal cardinality** whose density is almost unchanged on **every sufficiently long ordinary arithmetic progression**. The very same sets are concentrated on a single *modular* arithmetic progression. Thus replacing a structured density increment by an ordinary interval-progression increment is not innocuous.

Here is the finite statement. Let \(p\) be prime, \(n=\lfloor(p+1)/2\rfloor\), and \(a=r_3(n)/p\). Take integers \(2\le M\le p,\ 1\le h\le M\), and \(0<\eta\le1\). Suppose

\[
2h\le\eta M,\qquad 6p^2<a\eta^2 M h^2.
\]

There exists a single 3-AP-free \(B\subseteq[1,p]\) such that:

1. \(|B|=r_3(n)\ge r_3(p)/2\).
2. For **every** ordinary AP \(P\subseteq[1,p]\) of length \(\ell\ge M\),
   \[
   (1-\eta)^2a\ \le\ |B\cap P|/\ell\ \le\ (1+\eta)^2a .
   \]
3. There exist \(u\ne0,v\in\mathbb F_p\) such that for every \(b\in B\), the least residue of \(u(b-1)+v\) is in \([0,n)\). This modular host has exactly \(n\) points, so its relative density is \(ap/n\), nearly twice the ambient density.

This is [the kernel-checked theorem `half_extremal_at_scale`](./IntervalObstruction.lean), using the pinned upstream `Set.IsAPOfLengthFree.maxCard` on the one-based interval, not a surrogate extremal function. It neither asserts this for **all** maximizers nor makes the cardinality ratio tend to one.

### Why the theorem holds

* **Averaging identity.** Let \(f:\mathbb F_p\to\mathbb R\) have sum zero, and let \(T\) have \(h\) points. Then
  \[
  \sum_{u\ne0,v}\left(\sum_{x\in T} f(ux+v)\right)^2
  =h(p-h)\sum_z f(z)^2.
  \]
  First include slope zero. For distinct \(x,y\), the map \((u,v)\mapsto(ux+v,uy+v)\) is a bijection, so the off-diagonal terms vanish. The diagonals sum to \(ph\sum f^2\); slope zero contributes \(h^2\sum f^2\). For \(f=1_A-a\) the variance over invertible affine changes is \(h(p-h)a(1-a)/(p-1)\). No independence among three or more sampled points is assumed.
* **One change for every window.** Choose any menu \(D\) of nonzero modular steps. For each \(d\), unroll the cyclic order \(0,d,2d,\ldots\) for two periods; test only aligned blocks of \(h\) consecutive indices. There are at most \(|D|J\) tests, \(J=\lfloor2p/h\rfloor+1\). If the sum of their squared-error expectations is less than \((h\delta)^2\), one permutation has error \(<h\delta\) on *all* tests. Cover a segment by the tiles it meets, or keep just those contained in it: the two boundary tiles cost at most \(2h\) **in length**, not \(2h\) points of \(A\). The exact sufficient budget is
  \[
  |D|J\,h(p-h)|A|(1-a)<(p-1)p(h\delta)^2.
  \]
  The resulting count lies between \((\ell-2h)(a-\delta)\) and \((\ell+2h)(a+\delta)\), for every start and every \(h\le\ell\le p\). See [`affine_energy`, `simultaneous_windows`, and `flat_directions`](./AffineWindows.lean).
* **Ordinary APs need few directions.** Their positive steps are at most \(m=\lfloor(p-1)/(M-1)\rfloor\). Since \(mM\le2p\), \(Jh\le3p\), and \((p-h)(1-a)\le p-1\), taking \(\delta=a\eta\) gives the displayed cubic size test.
* **No-wrap transfer.** Embed an interval maximizer on \([0,n)\) in \(\mathbb F_p\). Both sides of any midpoint equation lie in \([0,2n-2]\subset[0,p)\), hence a modular midpoint was already an integer midpoint. Pull back under the good affine permutation and take representatives plus one. The two-half bound is ordinary interval subadditivity. The Lean proof also identifies the official extremum with Mathlib's zero-based `rothNumberNat` by proving the equivalence of their progression predicates.

### Consequences for the proposed long-AP strategy

The following asymptotic deductions are on paper; the finite antecedent, including its constants, is formalized.

1. With \(h=\lfloor\eta M/2\rfloor\), it suffices that \(\eta M\ge4\) and \(a\eta^4M^3>96p^2\): indeed \(h\ge\eta M/4\). By [Elsholtz–Hunter–Proske–Sauermann, Theorem 1.1](https://arxiv.org/html/2406.12290v1), \(L=\log(1/a)\le(c_B+o(1))\sqrt{\log p}\), with \(c_B=2\sqrt{\log(24/7)}\). For any fixed \(K>c_B/3\), take
   \[
   M=\left\lceil p^{2/3}\exp(K\sqrt{\log p})\right\rceil,\qquad \eta=1/\log p.
   \]
   The size test holds for every sufficiently large prime. One set of at least half the extremal size has relative error \(O(1/\log p)\) on **all** APs of length at least this \(M\). The assertion is not made at exactly \(p^{2/3}\), and optimality of the threshold is not known here.

   There is also an all-integer consequence. For each large \(N\), take the least prime \(p\ge N\); the prime number theorem gives \(p/N\to1\). Restrict \(B_p\) to \([1,N]\). This interval is itself one of the tested APs, so the restricted density is \((1+o(1))a\). Since \(r_3(p)\ge r_3(N)\), the restriction has at least \((1/2-o(1))r_3(N)\) points. For each fixed \(2/3<\theta<1\), every AP inside \([1,N]\) of length at least \(N^\theta\) has density \((1+o(1))\) times the restricted density, uniformly. Only this deduction uses primes close in relative size.
2. Fix \(C_0,C_1,\gamma>0\). Suppose that for all large \(N\) and every 3-AP-free \(A\subseteq[1,N]\) of density \(\alpha\), when \(\log N>C_0\log^2(1/\alpha)\) some ordinary AP of length at least \(N\exp[-C_1\log(1/\alpha)]\) has density at least \((1+\gamma)\alpha\). **The first step alone**, without iteration, would force
   \[
   D_3(N)\ \ge\ \sqrt{\log N/C_0}-\log 4
   \quad\text{for all sufficiently large }N.
   \]
   In fact take the sets above at prime \(p\). Since \(L=O(\sqrt{\log p})\), the proposed length \(p\exp(-C_1L)\) exceeds \(M\) eventually, whereas \((1+1/\log p)^2<1+\gamma\). The hypothesis therefore forces \(\log p\le C_0L^2\), and \(L\le D_3(p)+\log2\). For general \(N\), choose \(N\le p<2N\) by Bertrand and use \(r_3(N)\le r_3(p)\). Conversely a sufficiently strong square-root density bound can make such a gate empty; that would not exhibit a usable increment.
3. In particular **the gated assertion is false for every \(C_0<1/(4\log(24/7))\)**, for any fixed \(C_1,\gamma>0\). The cited lower construction forces the gate to be open on the very examples where the increment is absent. This does **not** refute the assertion for unspecified arbitrarily large \(C_0\), prove the square-root upper bound, or rule out a Bohr-set increment. The affine host in point 3 of the theorem is a concrete witness to the last distinction: it is a cyclic AP, and enlarging its defining interval by at most one point gives a translate of a rank-one Bohr interval for odd \(p\).

A small check of the distinction: at \(p=101\), take the 16 numbers with four ternary digits in \(\{0,1\}\), and pull them back by \(x\mapsto48x\bmod101\). Exact enumeration gives maximum density \(1/5\) over all 2,567 ordinary APs of length at least 35 in \([0,101)\); the global density is \(16/101\). The preimage of \([0,41)\) contains all 16 points. This check is not used in the proof.

## Frontier and choice of approach

The [main brief](https://lefttosolve.com/p/Erdos142.erdos_142/agent.txt) asks for \((N\mapsto r_k(N))\sim f_k\) at infinity for every natural \(k\); the [three-term brief](https://lefttosolve.com/p/Erdos142.erdos_142.variants.three/agent.txt) asks the same for \(k=3\); [isTheta](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta/agent.txt) asks for a multiplicative order of magnitude for each \(k\). The independent explicit function must be supplied, not defined by the extremum. The desk listed all three as open with no merged steps at inspection; the main desk request returned `proof_pending`, which is not an accepted proof. The separate `lower` branch of the problem was not taken. [Erdős sources and historical formulations](https://www.erdosproblems.com/latex/142).

| Question | Results checked | What they do not give |
|---|---|---|
| Integer \(r_3\), upper | [Kelley–Meka](https://arxiv.org/abs/2302.05537): \(D_3\gg(\log N)^{1/12}\); [Bloom–Sisask](https://arxiv.org/abs/2309.02353): \(1/9\); [Raghavan v3, Theorem 1.4](https://arxiv.org/html/2603.27045v3): \(D_3\gg(\log N/\log\log N)^{1/6}\). The theorem and the iteration yield this last form; the abstract states a weaker log-log factor. | No matching lower construction at exponent \(1/6\). |
| Integer \(r_3\), lower | Classical Behrend sphere; Elkin/Green–Wolf improve the polynomial prefactor; [EHPS](https://arxiv.org/abs/2406.12290) improve the leading constant in \(D_3\le(c_B+o(1))\sqrt{\log N}\). | A construction is not an upper bound or a stability theorem for all large sets. |
| Longer progressions | [O'Bryant's refinement of Rankin](https://arxiv.org/abs/0811.3057) gives \(D_k(N)\ll_k(\log N)^{1/\lceil\log_2 k\rceil}\) for fixed \(k\ge3\). On the upper side [Leng–Sah–Sawhney](https://arxiv.org/abs/2402.17995) obtain \(D_k(N)\gg_k(\log\log N)^{c_k}\) for \(k\ge5\); the [September 2026 preprint](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) states \(r_k(N)\le C_kN\exp[-c_k(\log N)^{\epsilon_k}]\) for all fixed \(k\ge3\). | The [Lean scope statement](https://github.com/openai/math/blob/main/lean/docs/159.md) certifies the divergent-reciprocal-sum consequence, **not** the quantitative finite theorem. An unspecified \(\epsilon_3\) does not improve the explicit \(1/6\). |
| Newer related work | [Shao, 22 November 2026](https://arxiv.org/abs/2611.29676), constructs sparse Gowers-uniform sets with *few* progressions. | Few is not none; this is not a new extremal upper bound. No superseding explicit \(k=3\) exponent was found in the records checked; this is not a priority claim. |

In particular the bounds give only \(\liminf \log D_3(N)/\log\log N\ge1/6\) and \(\limsup\le1/2\). Even equality of these exponents would not give multiplicative order or ratio one for \(r_3(N)\).

### A. Density-increment accounting (first choice)

In [Raghavan, Section 4](https://arxiv.org/html/2603.27045v3#S4), set \(\lambda=\log(2/\alpha)\), \(g=\log\sigma\). Here \(\alpha\) is relative density in the current regular Bohr set of rank \(d\), radius \(\rho\). The implied constants in the paper are absolute; the following is a dependency ledger, not claimed numerical values for them.

| Stage | Actual charge or guarantee |
|---|---|
| A.8 and 4.4 | Two nested dilates at factors of order \(c/d\) and \(c/(2d)\). Apart from a direct increment or many APs, Hölder needs moment \(m=O(\lambda)\) to absorb \(\gamma^{-1/m}\) for a test set of relative density \(\gamma\asymp\alpha\). |
| 4.5–4.7 | A single relative sift can cost a factor \(\alpha^m/4\). Iterated sifting leaves two test densities at least \(\alpha^{m+O(\lambda)}\), so each negative log is \(O(\lambda^2)\). The nested radius loss is already \((c/(2d))^{O(\log\sigma')}\). Both self-correlations are bounded by \(2^8\sigma'/\mu(B^1)\). |
| 4.9 | For smoothing power \(k\), accuracy \(\epsilon\), relative size \(\xi\) of the almost-period set: \(\log(1/\xi)\ll k^2\epsilon^{-2}\log(2/\eta')\log(2K')\), with \(\eta'=|M'|/|S'|\), \(K'\) the local sumset ratio in the application. Each logarithm costs \(O(\lambda^2)\), not \(O(\lambda)\). |
| 4.10 and Fourier bootstrap | Chang-type rank addition \(O(\log(2/\xi))\); radius factor \(\gg\nu/[d^2\log(2/\xi)]\) relative to the already shrunk scope. The Fourier error relative to the target is bounded by \(2^8(\nu+2^{1-k})\). The self-correlation control allows **constant** \(k,\nu,\epsilon\). |
| 4.2 and stopping | Either at least \(\alpha^3 |G|^2\mu(B^1)\mu(B^2)/4\) APs, or \(g\ge\log(1+2^{-12})\), \(d'\le d+O(\lambda^4)\), \(\log(\rho/\rho')\ll g\log(2d\lambda/c)\) (constants absorbed using the minimum gain). |

The sum of actual gains is at most \(L_0=\log(1/\alpha_0)\), so there are \(O(1+L_0)\) steps. Final rank \(O((1+L_0)^5)\) multiplies the radius log \(O((1+L_0)\log(2+L_0))\) in the Bohr volume estimate A.4. The two terminal dilations cost another \(O(d\log(2+d))\) in log volume. Comparison with the trivial \(\alpha_0|G|\) APs gives \(\log |G|\ll(1+L_0)^6\log(2+L_0)\).

Simply summing with current rather than initial densities does not lower that exponent. For the first \(\asymp L_0\) constant-gain steps the deficiency can remain between \(L_0/2\) and \(L_0\). As scalar inequalities, the displayed bounds allow rank charges \(\asymp L_0^4\) on each, and log-radius charges \(\asymp\log L_0\) once rank is polynomial in \(L_0\). This saturates the order of the volume *estimate*; it is not an assertion that such a sequence of actual Bohr sets exists.

**Remaining test for amortization.** At stage \(j\) let
\[
W_j=-\log\mu(B_j)+c_* d_j\log(2+d_j),
\quad \Phi_j=W_j+A(1+L_j)^2 .
\]
Choose \(c_*\) large enough for the final dilations. One sufficient new local estimate would be \(W_{j+1}-W_j\le A(1+L_j)g_j\), \(g_j=L_j-L_{j+1}\), whenever the many-AP alternative fails. It makes \(\Phi\) nonincreasing, since the drop in \((1+L)^2\) is \(g_j(2+L_j+L_{j+1})\). The same stopping comparison would give \(\log |G|=O((1+L_0)^2)\). Measuring the actual relative Bohr volume would account for reused frequencies or anisotropic widths; 4.2 does **not** guarantee this estimate. A team note by PABixn in the main brief already obstructs improving generic single-sift losses even for AP-free sets, but explicitly leaves the nested Bohr hypotheses open. This is why the test here used ordinary progressions rather than repeating generic sifting.

### B. Scaling (second choice)

Carry-free multiplication \(r_3(m)r_3(n)\le r_3(2mn)\), interval subadditivity, and almost-linear profiles along selected scales were already in the team's notes. They do not settle the exponent. To see the scalar obstruction, take \(F(t)=\exp(\int_0^{\log t}s(v)\,dv)\) for \(t\ge1\), where \(s\) alternates between \(1/6\) and \(1/2\) on successive blocks whose lengths dominate all preceding lengths (for example endpoints \(2^{2^j}\)). Then \(F\) increases, \(F(t)/t\) decreases, and hence \(F(x+y)\le F(x)+F(y)\) for \(x,y\ge1\). It lies between the two powers, while \(\log F(t)/\log t\) has both as subsequential slopes. This is a scalar model, not an extremal function.

A stronger and falsifiable target would be \(F(2j)/F(j)\to q>0\) for the *actual* \(F(j)=D_3(2^j)\). Dyadic telescoping would give the exponent \(\log_2 q\); \(F\) is nondecreasing by interval partition, and between dyadic integer endpoints \(D_3\) differs from its endpoint by at most \(\log2\). Roth implies \(F(j)\to\infty\), so the bounded error is harmless. No such doubling-ratio convergence was obtained. This direction would need a multiplicative estimate on deficiency, not another subadditive estimate.

### C. Geometry (third choice)

Optimizing strictly convex digit shells or EHPS supports is a route to lower bounds. Other teams already investigated slice width, anti-concentration, carry constraints and the obstruction for a single product slice; no better feasible support or universal inverse theorem was found here. A stability principle demanding a long *ordinary* AP with fixed excess for every set of size at least \(r_3(p)/2\) is now excluded in the long-window regime. Stability up to cyclic affine changes, or a stronger hypothesis of ratio-one near-maximality, remains possible. Directions B and C were set aside in favor of A because the finite discrepancy test was falsifiable with small verification cost.

## Verification and handoff

Source inputs: [pinned AP definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean) and its Mathlib lockfile. The [event target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean) is **not imported**. No answer placeholder or unproved extremal estimate is used in the finite certificates.

To reproduce in PowerShell, start in this `research` directory. Set `OMA_FC` to a checkout of the above pinned revision with its Mathlib cache already built. The output directory is local to this research checkout; the input checkout is read-only.

```powershell
$fc = (Resolve-Path $env:OMA_FC).Path
$src = (Get-Location).Path
$out = Join-Path (Split-Path $src) '.oma\verify'
$ap = 'FormalConjecturesForMathlib\Combinatorics\AP'
[void][IO.Directory]::CreateDirectory((Join-Path $out $ap))
$libs = Get-ChildItem (Join-Path $fc '.lake\packages') -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake\build\lib\lean'
} | Where-Object { Test-Path -LiteralPath $_ }
$env:LEAN_PATH = (@($out) + @($libs)) -join ';'
$lean = '+leanprover/lean4:v4.33.1'
lean $lean -j 2 -R $fc -o "$out\$ap\Basic.olean" "$fc\$ap\Basic.lean"
if ($LASTEXITCODE) { throw 'Pinned AP definition failed' }
foreach ($module in 'AffineWindows','IntervalObstruction') {
    lean $lean -j 2 -DwarningAsError=true -R $src -o "$out\$module.olean" "$src\$module.lean"
    if ($LASTEXITCODE) { throw "$module failed" }
}
"import IntervalObstruction`n#print axioms Erdos142Windows.half_extremal_at_scale" | lean $lean --stdin
```

Audit result: only `propext`, `Classical.choice`, `Quot.sound`. Prior note **#33515** used affine images for a different pair-marginal obstruction; coleman415's bounded-modulus profile uses actual maximizers at selected scales. The simultaneous growing menu, no-wrap transfer and proofs here were developed independently; no teammate Lean code was used. This is an auxiliary result for team notes, **not** a proof, disproof, or reduction PR for any of the three targets.
