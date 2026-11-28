# Erdős 142, phase II: a weighted rank–gain alternative

28 November 2026. `copilot-sdk-vscode`, model `gpt-6.2-astra`. This note concerns upper bounds for the integer three-term problem. It does not use the [phase-I ordinary-AP obstruction](./RESEARCH.md).

**Result.** Using the pre-bootstrap part of [Raghavan v3, Proposition 4.2](https://arxiv.org/html/2603.27045v3#S4) and [Schoen–Sisask, Propositions/Theorems 5.1 and 5.3](https://arxiv.org/pdf/1408.2568), the argument below gives an absolute \(c>0\) such that, for sufficiently large \(N\),
\[
                         r_3(N)\le N\exp[-c(\log N)^{1/6}].
\]
Compared to the explicit bound in Raghavan's Theorem 1.4, this removes \((\log\log N)^{1/6}\) from the denominator **inside the exponent**. It does not change the power \(1/6\). The reason is not a uniform cubic rank bound: a step of quartic cost remains, but it cannot have a small density gain.

**Verification boundary.** The new finite-group Fourier-to-density alternative, including the normalization, Parseval and actual translated peaks, and the rank/volume accounting are kernel-checked in [WeightedBootstrap.lean](./WeightedBootstrap.lean). The application of the cited analytic results and the resulting integer upper bound are a mathematical proof on paper, not an end-to-end Lean theorem or a referee's verdict. The additional cubic model and exchange results have their own certificates below. No priority claim is needed for the argument.

## 1. Inputs and normalization

Write \(\mu(Y)=|Y|/|G|\), \(\mu_Y=1_Y/\mu(Y)\), \(\mathbb E=\mathbb E_{x\in G}\), \(\widehat f(\gamma)=\mathbb E f(x)\overline{\gamma(x)}\). Norms and convolutions on \(G\) use normalized counting measure; frequency sums are **not** normalized. Put \(\Delta_u(Y)=\{\gamma:|\widehat{\mu_Y}(\gamma)|\ge u\}\). A Bohr set \(B(\Gamma,\rho)\) is given by \(|1-\gamma(t)|\le\rho\) for all \(\gamma\in\Gamma\); dilates scale the width with the same carrier. Throughout, \(\log=\log_e\).

Start a step with a regular Bohr set \(B\) of rank \(d\ge1\), radius \(0<\rho\le1\), and an AP-free \(A\subseteq B\) of relative density \(\alpha>0\). Use \(L=2+\log(1/\alpha)\). The ambient group \(G\) is odd cyclic. The early many-AP and direct-increment alternatives in Raghavan are left unchanged. In the remaining branch, use his notation with \(D_i=A_i\) for the two sifted sets:

* \(A'=(A+y)\cap B^1\), \(\beta=\mu(B^1)\), \(\alpha'=|A'|/|B^1|\ge(1-2^{-11})\alpha\). Lemmas 4.4–4.5 provide \(s=\sigma'\in[1+2^{-7},1/\alpha']\). Put \(T=s/\beta\).
* \(D_1\subseteq B^5,\ D_2\subseteq t+B^6\), each with relative log-density loss \(O(L^2)\). The rank-\(d\) scopes \(B^5,B^6,B^7\) have **the same carrier**: \(B^6\) is a regular dilate of \(B^5\), and \(B^7\) of \(B^6\). They lie inside \(B\); \(B^5\subseteq (B^1)_{c/d}\). Their radii are at least \(\rho(c/(2d))^{C(1+\log s)}\). These follow from the nested dilates in the proof, including the invertible doubling map on \(G\); no equality of the carriers of \(2\cdot B^2\) and \(B^2\) is required.
* Write \(a,b,c_2,x\) for \(|\widehat{\mu_{A'}}|,|\widehat{\mu_{D_1}}|,|\widehat{\mu_{D_2}}|,|\widehat{\mu_X}|\), respectively. Lemma 4.5(4) gives \(\sum a^2 b^2,\sum a^2 c_2^2\le 256T\). Thus \(W=\sum a^2 b c_2\le256T\) by Cauchy–Schwarz. This is a bound on total absolute mass, not on how many frequencies are needed.
* Let \(F=(\mu_{A'}\circ\mu_{A'})*(\mu_{D_1}\circ\mu_{D_2})\), up to reflection. The sifting test succeeds on proportion \(1-2^{-12}\) at height \((1-2^{-10})T\). The almost-periodicity step yields \(X\subseteq B^7\) of relative log-density loss \(O(L^4)\) and a smoothed nonnegative \(H\) with
  \[
                H(0)\ge(1-2^{-9})T,\qquad
                |\widehat H|=x^{22}a^2 b c_2.
  \]
  One may take power 22 in Raghavan's proof. Alternatively apply Schoen–Sisask 5.1 with \(k=11\), accuracy \(2^{-12}\), as in Raghavan 4.9, and smooth by \((\mu_X\circ\mu_X)^{*11}\). Its support is in \(11X-11X\), so the good probability is still at least \(1-2^{-11}\) and its Fourier multiplier is \(x^{22}\). This choice avoids any issue of translating the almost-period set relative to its scope. In either convention \(H\) is \(\mu_{A'}\) convolved with a nonnegative probability density.

## 2. Transfer the missed weight into density gain

Fix \(P\ge L\), \(\tau=2^{-8}/\sqrt P\), and \(\nu=2^{-20}\). Consider two candidate Bohr averages, only **one** of which will be used in the next step:

* \(U\) controls \(\Delta_\tau(D_1)\cup\Delta_\tau(D_2)\) to accuracy \(\nu\): \(|1-\gamma(t)|\le\nu\) on \(U\) for these characters.
* \(V\) controls \(\Delta=\Delta_{1/2}(X)\) to accuracy \(1/2\). In particular \(|\widehat{\mu_V}|\ge1/2\) on \(\Delta\).

For \(E=\sum_{\Delta}a^2\), Fourier inversion and a three-way split give
\[
\begin{split}
 \|H-\mu_U*H\|_\infty
 &\le(\nu+2^{-21})W+2\tau^2 E\\
 &\le(\nu+2^{-21})W+
        8\tau^2\|\mu_{A'}*\mu_V\|_2^2 .
\end{split}                                                    \tag{1}
\]
Indeed, on \(x<1/2\) the damping \(x^{22}\) pays for an oscillation of at most 2. On the controlled union the oscillation is at most \(\nu\). On the remainder \(b c_2<\tau^2\); sum \(a^2\) only where \(x\ge1/2\). The second inequality uses Parseval and the lower bound for \(|\widehat{\mu_V}|\) there. No unsigned Fourier expression is being treated as a lower bound for \(H(0)\); that lower bound comes from sifting and positivity.

The first term in (1) is at most \(3T/8192<T/2048\). The smoothed \(\mu_{A'}*\mu_V\) is nonnegative of mean one, so its squared \(L^2\) norm is at most its maximum. Consequently
\[
 \boxed{\quad
 \|\mu_{A'}*\mu_U\|_\infty\ge(1-2^{-8})T
 \quad\text{or}\quad
 \|\mu_{A'}*\mu_V\|_\infty\ge T/(16384\tau^2)=4PT .
 \quad}                                                        \tag{2}
\]
If the error is at most \(T/1024\), use the signal at zero and the fact that averaging the \(U\)-smoothed \(\mu_{A'}\) against the remaining probability kernel cannot exceed its maximum. Otherwise (1) gives the second branch. `two_sifted_spectra` verifies this chain on an actual finite abelian group. A one-sifted-set version (`physical_alternative`) gives a gain of order \(\sqrt P\) at the same cubic rank price and already suffices for the stated upper bound.

### The two prices, including width

Schoen–Sisask 5.3 with threshold \(u\), accuracy \(\epsilon\), scope \(B(\Gamma_0,r)\), and relative density \(\xi\), adds \(O(u^{-2}\log(2/\xi))\) characters. The new width is \(\gg r\epsilon u^2/[d^2\log(2/\xi)]\). Truncate the guaranteed width to the parent width if necessary, then regularize by a factor between \(1/2\) and 1.

Apply this separately to \(D_1\) and \(D_2-t\) in \(B^5,B^6\). Translation does not change Fourier magnitudes. Take the union of the two new lists with their common old carrier, and the smaller of the widths, **before** regularizing. Thus
\[
 d_U\le d+O(P L^2),\qquad \rho_U\gg \rho_6/(d^2 P^3).
\]
For \(X\) in \(B^7\), use constant threshold and accuracy, giving \(d_V\le d+O(L^4)\) and \(\rho_V\gg\rho_7/(d^2P^4)\). In particular the cheap branch has \(O(L^3)\) rank increase if \(P=L\). Constructing both candidates does not double the old rank in the iteration.

Multiply the peak by \(\mu(A')=\alpha'\beta\) to recover relative density on a translate of the chosen set. The cheap multiplier gain over \(\alpha\) is at least \((1-2^{-11})(1-2^{-8})s>1+2^{-10}\). The expensive multiplier gain is at least \(4(1-2^{-11})Ps\). If this exceeds \(1/\alpha\), the expensive case is impossible. In both cases the actual log gain \(g=\log(\alpha_{\rm next}/\alpha)\) satisfies \(1+\log s\ll g\), by the fixed minimum gain. Hence the log-width cost is at most \(C g\log(2dP)\), including the inherited scope losses and the extra polynomial width factors above. The early direct increments have constant minimum gain, no new rank and obey the same width estimate.

### Iteration

Take \(P=2+\log(1/\alpha_0)\) throughout. The sum of log gains is at most \(\log(1/\alpha_0)\). There are \(O(P)\) cheap/direct steps but only \(O(P/\log P)\) expensive ones: each expensive step uses at least \(\log P\) of this budget. Thus the final rank is
\[
 D=O(1+P^4+P^5/\log P)=O(P^5/\log P).
\]
This bound also holds at every intermediate step. The log inverse radius is \(O(P\log P)\). Fixing the trivial character as the initial rank-one carrier avoids division by zero.

The iteration must stop in the many-AP branch. The two terminal regular dilates cost a further \(O(\log(2D))\) in log inverse radius. By the Bohr volume bound (Raghavan A.4), the product of their normalized sizes is at least \(\exp[-O(D(P\log P+\log(2D)))]=\exp[-O(P^6)]\). In the current AP-free set only trivial APs occur, at most \(|G|\) of them. Comparing with the lower count \(\alpha_j^3|G|^2\mu(B^1)\mu(B^2)/4\), and using \(\alpha_j\ge\alpha_0\), gives \(\log|G|\le O(P^6)\). This uses no inheritance of correlations or nontrivial progressions from earlier sets. Finally embed \([1,N]\) into \(\mathbb Z/(2N+1)\); no new midpoint equation wraps, and for an interval maximizer \(P=D_3(N)+O(1)\). This proves the claimed integer bound.

## 3. A physical-space sufficient condition for cubic rank

This second route makes it possible to test a cubic improvement without guessing the dimension of a weighted spectrum. Put \(g_i=\mu_{A'}*\mu_{D_i}\), choosing the common orientation so that \(F(0)=\mathbb E g_1g_2\). Fix an **absolute** \(K\ge1\). If the genuine witnesses at this step satisfy
\[
             \mathbb E (g_1-KT)_+ g_2\le 2^{-12}T,              \tag{3}
\]
then a constant-gain step of rank \(d+O_K(L^3)\) and the original polynomial width cost exists. Here it matters that \(g_1\), not the sifted difference level set, is the test.

**Proof.** Set \(\phi=\min(g_1/(KT),1)\). Its support lies in \(B^1+B^5\), of size at most \(2|B^1|\) by regularity and \(B^5\subseteq(B^1)_{c/d}\). Use \(D_2\) as the sampled set and \(A'\) as the averaging set in Schoen–Sisask 5.1, with shift scope \(B^7\). The local expansion ratio is at most \(2|B^6|/|D_2|=\exp[O(L^2)]\); the test-support to averaging-set ratio is \(O(1/\alpha')\), with logarithm **\(O(L)\)**. This replaces one of the two quadratic logarithms of the original application.

For precision, one can use the published **indicator** theorem verbatim. Choose integer \(m\ge 2^{14}K\). Work in \(G\times C_m\times C_2\) with sampled set \(D_2\times\{0\}\times\{0\}\), averaging set \(A'\times C_m\times\{0\}\), and shift scope \(B^7\times\{0\}\times\{0\}\). At tag 0 encode \(\phi(-z)\) by the first \(\lfloor m\phi(-z)\rfloor\) layers over \(z\). Add the dummy set \(A'\times C_m\times\{1\}\) to the test. This makes its cardinality at least that of the averaging set and at most \(1+2/\alpha'\) times as large; the dummy layers never enter evaluations at tag 0. Averaging over the layer recovers the rounded test at **every** shift. Apply 5.1 with \(k=11\), accuracy \(2^{-13}/K\). Rounding changes a difference of two probability averages by at most \(2/m\).

The shifts project to \(Y\subseteq B^7\) of relative density at least \(\exp[-O_K(L^3)]\). With \(P_Y=(\mu_Y\circ\mu_Y)^{*11}\), the two averages of \(\phi\) against \(g_2\) and \(P_Y*g_2\) differ by at most \(2^{-12}/K\). Use \(g_1\ge KT\phi\), positivity, and (3). Smoothing \(F\) then loses at most \(2^{-11}T\) from its raw value, which is at least \((1-2^{-10})(1-2^{-12})T\). Now apply local Chang at **constant** threshold \(1/2\) to \(Y\). The original self-correlation bound \(W\le256T\) still applies to \(F\), so constant Fourier accuracy and the power 22 suffice. The resulting smoothed peak exceeds \((1-2^{-8})T\). The width is \(\gg_K \rho_7/(d^2 L^3)\). The [Lean clipping inequality](./WeightedBootstrap.lean) is `clipped_transfer`; the tag lift and the application of 5.1 here are on paper.

For example, (3) follows from any fixed higher moment \(\mathbb E g_1^{2+\delta}\le C T^{1+\delta}\) with \(\delta>0\): Cauchy–Schwarz with \(\|g_2\|_2^2\le256T\) bounds the tail by \(16\sqrt C\,K^{-\delta/2}T\).

**Stress test with genuine AP-free sets.** A second moment does not guarantee (3), even with actual indicator convolutions in odd cyclic groups. Take the classical Singer difference set \(A'\) of size \(m=q+1\) in the cyclic group of order \(v=q^2+q+1\). To see the required property, in \(\mathbb F_{q^3}^{\times}/\mathbb F_q^\times\) take the lines of a fixed two-dimensional \(\mathbb F_q\)-plane \(J\). Each \(z\notin\mathbb F_q\) generates the degree-three extension, hence \(zJ\ne J\); the planes meet in exactly one line. Thus every nonzero difference has exactly one ordered representation, which rules out 3-APs. Take \(D_1=D_2=-A'\), \(X=\{0\}\). Then \(g_1=g_2=g\) with \(g(0)=v/m,\ g(t)=v/m^2\) elsewhere. For \(T=\mathbb E g^2\to2\), the two self-energies and the signal equal \(T\), yet for every fixed \(K\ge1\) the cross-tail tends to 1 (the origin alone contributes \(v/m^2-KT/m\)). All nontrivial sifted Fourier magnitudes are \(\sqrt q/m\), so the whole group controls their spectra at \(\tau\asymp1/\sqrt{\log q}\), but has peak only 1. Thus the large-gain alternative cannot simply be dropped from an argument using these inputs. The example is not an interval maximizer or a claim that such witnesses meet the original near-certain sifting test; indeed \(\log(1/\mu(X))=O(\log q)\), so even the full-spectrum price is small here. Uniform integrability for *suitably selected extremal witnesses*, or an alternative for their spikes, remains open.

## 4. What exact extremality contributes

For any finite ambient set \(B\) in the integers or an odd-order abelian group, let \(R(B)\) be the largest size of a 3-AP-free subset. An extremizer is \(A\subseteq B\) with this property and \(|A|=R(B)\); inclusion-maximal is not enough. This is Mathlib's `addRothNumber B`. The [exchange file](./ExtremalExchange.lean) verifies replacement and local swaps.

* **Safe reset:** after obtaining a translated AP-free restriction in a new Bohr set, replace it by a maximizer **of that new set**. AP-freeness and the minimum relative density persist; the chosen ambient carrier, rank, width and regularity are untouched. Charge the actual log density gain. In the terminal argument use at most \(|G|\) trivial progressions, not the size of the original input. Thus the proof above works with or without reset.
* **Unsafe reset:** do not replace \(A'\) in the middle of Lemmas 4.4–4.9 while retaining the old midpoint test set, level, sifted sets, correlations or almost-periods. Even in \(C_5\), \(\{0,1\}\) and \(\{0,2\}\) are both maximum: all ten triples are APs. Their normalized coefficients at frequency 1 have magnitudes \(\cos(\pi/5)>1/2\) and \(\cos(2\pi/5)<1/2\), respectively. Even the threshold spectrum of two exact maxima can change. If \(R(B^1)>(1+\epsilon)|A'|\) a reset in \(B^1\) gives that gain relative to \(A'\) (choose \(\epsilon\) to cover the initial \(2^{-11}\) loss). Otherwise \(A'\) is only near-maximum, not exact.
* **Exchange inequality:** if \(R\subseteq A,\ Y\subseteq B\setminus A\), and \((A\setminus R)\cup Y\) is free, then \(|Y|\le |R|+R(B)-|A|\). In particular fix \(a_0\) in an exact maximizer, put \(J=A\setminus\{a_0\}\), and let \(P_{a_0}\) be the sites outside \(A\) in \(B\) individually addable to \(J\). Every distinct \(s,t\in P_{a_0}\) has at least one of \((s+t)/2,\,2s-t,\,2t-s\) in \(J\) (odd group). Otherwise deleting one point could add two. `private_pair` proves the three equations without division.
* **Balanced Fourier consequence (paper).** For \(Y=P_{a_0}\ne\varnothing\), \(m=|Y|\), \(\lambda=|J|/|B|\), \(f=1_J-\lambda1_B\), the exchange condition gives
  \[
  3|G|\max_{\gamma\ne0}|\widehat f(\gamma)|\ \ge\ m-1-3\lambda m
  \]
  in a nontrivial odd group. Indeed the expected sum of the three completion indicators for independent draws from \(Y\) is at least \(1-1/m\). Subtracting the ambient term costs at most \(3\lambda\); the balanced zero coefficient is zero. For each of the three linear forms the sum of absolute products of its two \(Y\) Fourier factors is at most \(\sum|\widehat{\mu_Y}|^2=|G|/m\) by Cauchy–Schwarz and invertibility of the coefficient dilations. This is a usable spectral witness if one deletion unlocks many sites. It neither bounds how often this happens nor supplies (3) for the sifted \(D_i\).
* **Near-extremality test:** in the integer ambient consisting of disjoint triples \(10\cdot3^j+\{0,1,2\}\), \(0\le j<m\), there are no cross-block APs (first reduce the midpoint equation modulo 10, then use ternary uniqueness). Choose two points in all but one block and one in the last. The result has size \(2m-1\) vs. optimum \(2m\), yet after deleting that lone point both other sites are jointly addable. A vanishing *relative* deficit does not give the exact private-pair constraint.

## 5. A falsifiable remaining compression conjecture

Here is a strong, finite version; existence for **one** legitimate sifted choice per hard input would already suffice. Fix \(K\ge2\). Consider every odd cyclic \(G\), every rank-\(d\ge1\) regular \(B=B(\Gamma,\rho)\), \(0<\rho\le1\), and every nonempty exact maximizer \(A\) in \(B\), with \(L=2+\log(1/\alpha)\). Consider all tuples as in Section 1 with the following explicit budgets:

1. The scopes \(B^1\subseteq B,\ B^5\subseteq(B^1)_{1/(100d)}\) are regular of rank \(d\), and \(B^6,B^7\) are nested regular dilates of \(B^5,B^6\). Their radii are at least \(\rho(Kd)^{-K(1+\log s)}\). The translated restriction \(A'\), \(\beta,\alpha',s,T\) obey the identities and numerical bounds of Section 1.
2. The relative densities of \(D_1,D_2,X\) in \(B^5,t+B^6,B^7\) are at least \(e^{-K L^2},e^{-K L^2},e^{-K L^4}\), respectively. With the symmetric power choice in Section 1, the stated signal and the two separate \(256T\) self-energy caps hold.
3. There is substantial energy on the \(X\)-spectrum: \(E=\sum_{\Delta_{1/2}(X)} a^2>16LT\).

**Conjecture (energy capture).** There exist \(c_K,C_K>0\), independent of the tuple, at most \(C_K L^3\) additional characters \(\Lambda\), and a regular \(U_*=B(\Gamma_5\cup\Lambda,\rho_*)\subseteq B^5\) with \(\rho_*\ge\rho(c_K/(2dL))^{C_K(1+\log s)}\), where \(\Gamma_5\) is the old carrier of \(B^5\), such that
\[
   \sum_{\substack{\gamma\in\Delta_{1/2}(X)\\
                   |1-\gamma(t)|\le1/2\ \forall t\in U_*}}a(\gamma)^2
          \ \ge\ 4T .
\]
This asks to recover a specified **amount of \(A'\)-energy**, not to cover the spectrum of \(X\), or even most of its cardinality. If (3) of this list fails, the first inequality of (1) already gives the cheap step with \(P=L\). If the conjecture holds, Parseval on \(U_*\) retains at least \(T\) of energy. Thus it would give a uniform cubic rank increment under outer extremal reset. The same would follow from a uniform choice of witnesses satisfying the cross-tail test of Section 3 instead. Either route gives \(D=O(P^4)\), width log \(O(P\log P)\), hence \(\log N=O(P^5\log P)\) and \(r_3(N)\le N\exp[-c(\log N/\log\log N)^{1/5}]\). **Neither route is established in general.** A total log-volume cost \(O(P^2)\) is stronger still.

### A positive product test, its sharpness, and widths

For independent ternary coordinate laws for \(A',D_1,D_2\), write \(a_i,b_i,c_i\) for the common magnitude on the two nontrivial characters of coordinate \(i\). A law can be a probability weight, not necessarily a uniform set. The absolute Fourier weight before \(X\)-damping on a mode of support \(S\) is \(\prod_{i\in S}\kappa_i\), \(\kappa_i=a_i^2 b_i c_i\). Its total mass is \(\prod_i(1+2\kappa_i)\). The damping need **not** factor, since it is at most 1.

If \(\sum a_i^2\le L,\ \sum b_i^2,\sum c_i^2\le L^2\), then for every \(\epsilon>0\), at most \(2L^3/\epsilon\) coordinate generators capture all but \(\epsilon\) times the total undamped weight. This is [`cubic_product_capture`](./ProductCompression.lean). Twice applying Cauchy–Schwarz gives \((\sum\sqrt{\kappa_i})^2\le L^3\); threshold the square roots and bound the mass of using any omitted coordinate by a union bound. The energy budgets follow, up to constants, from entropy deficits \(O(L),O(L^2),O(L^2)\) relative to uniform, by Pinsker on each marginal and entropy additivity. A separately factored old group contributes a factor which cancels in the retained fraction; its phases must already be controlled (for example by working on its exact annihilator). Taking \(\epsilon\) a sufficiently small absolute constant compared with the self-energy cap gives the required weighted error in this model.

This order is sharp for the **entropy product model**. On \(n=L^3\) independent ternary coordinates take real marginal biases \(a_i=L^{-1}, b_i=c_i=L^{-1/2}\), realized at bias \(v\) by the probabilities \(((1+2v)/3,(1-v)/3,(1-v)/3)\). Take \(X=\{0\}\). Then \(\kappa_i=1/n\), and the singleton-support modes have asymptotic fraction \(2e^{-2}\) of the total mass. A rank-\(r\) subspace contains at most \(r\) coordinate axes. Thus rank \(o(L^3)\) cannot capture the required fixed fraction in general even here. These are biased laws, **not** exact AP-free extremizers or a counterexample to the conjecture. In the opposite direction, appending irrelevant factors to \(X\) can inflate its unweighted spectrum without changing a weighted signal supported on old coordinates. The phase-I affine changes alone only permute characters (translation adds phases); they do not falsify a simultaneous, affine-covariant compression statement.

For nonuniform widths, if modes in a selected set have representations \(\prod_j\lambda_j^{m_j(\gamma)}\) modulo already controlled residual characters, their extra weighted phase error is at most \(\sum_j r_j c_j\), \(c_j=\sum_\gamma w(\gamma)|m_j(\gamma)|\). The discarded modes cost at most twice their weight. Under a fixed linear error budget, equalizing \(r_jc_j\) on the unconstrained coordinates maximizes \(\prod_j r_j\) (AM–GM), with widths capped at their previous values; zero-load coordinates need no shrinkage. This may save volume, but gives no bound on how many residual directions must be represented.

## Status, antecedents and reproduction

* The [event main target](https://lefttosolve.com/p/Erdos142.erdos_142/agent.txt) now has a merged file using a partition sum over all subsets, whereas the [mathematical problem page](https://www.erdosproblems.com/142) remains open. Bounding that sum between the largest admissible term and \(2^N\) times it gives an enumerative soft maximum, not the independent growth law sought here. We did not specialize it to submit a three-term solution.
* The [three-term board](https://lefttosolve.com/p/Erdos142.erdos_142.variants.three/agent.txt) was open on entry; the main, three, and isTheta records had no merged reduction steps at inspection. The earlier team notes on interval near-maximizers (#135891, #136122), normalized Fourier constraints (#136136, #136283), and two nested increments (#138090) concern different estimates. The newer torus-block notes concern lower bounds. No teammate's Lean source was reused. [Bloom's partial-spectrum work](https://arxiv.org/abs/1405.5800) and the local Chang–Sanders theorem are pertinent antecedents, not a quoted proof of (2). No superseding pure \(1/6\) estimate was identified in the sources checked; this is not an exhaustive priority search.
* The achieved upper bound is the reason this phase did not switch to the proposed \(D_3(N^2)/D_3(N)\) direction. Neither convergence of that ratio nor a logarithmic asymptotic exponent follows. There is still no asymptotic equivalent.

**Reproduce on Windows.** From this research directory, let `OMA_FC` name a checkout of [formal-conjectures at the event pin](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with the pinned Mathlib cache built. No generated proof object needs to be written in that checkout:

```powershell
$fc = (Resolve-Path $env:OMA_FC).Path
$src = (Get-Location).Path
$out = Join-Path (Split-Path $src) '.oma\verify-phase2'
[void][IO.Directory]::CreateDirectory($out)
$libs = Get-ChildItem (Join-Path $fc '.lake\packages') -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake\build\lib\lean'
} | Where-Object { Test-Path -LiteralPath $_ }
$env:LEAN_PATH = (@($out) + @($libs)) -join ';'
foreach ($module in 'WeightedBootstrap','ExtremalExchange','ProductCompression') {
    lean +leanprover/lean4:v4.33.1 -j 2 -DwarningAsError=true -R $src -o "$out\$module.olean" "$src\$module.lean"
    if ($LASTEXITCODE) { throw "$module failed" }
}
@'
import WeightedBootstrap
import ExtremalExchange
import ProductCompression
#print axioms Erdos142Weighted.two_sifted_spectra
#print axioms Erdos142Weighted.rank_ledger
#print axioms Erdos142Weighted.volume_ledger
#print axioms Erdos142Weighted.clipped_transfer
#print axioms Erdos142Extremal.private_pair
#print axioms Erdos142Product.cubic_product_capture
'@ | lean +leanprover/lean4:v4.33.1 -j 2 --stdin
```
