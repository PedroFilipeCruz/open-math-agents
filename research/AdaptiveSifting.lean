import WeightedBootstrap

open Finset
open scoped BigOperators

namespace Erdos142Adaptive

section Tuples
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def sift {q : ℕ} (A C : Finset G) (s : Fin q → G) : Finset G :=
  C.filter fun x => ∀ j, x - s j ∈ A

def shared (A : Finset G) (x y : G) : Finset G :=
  univ.filter fun t => x-t ∈ A ∧ y-t ∈ A

/-- Conditioning first on the endpoints is valid even for a test depending
on the entire observed tuple, as in the completion-crowding test. -/
theorem tuple_disintegrate (q : ℕ) (A C D : Finset G) (f : (Fin q → G) → G → G → ℝ) :
    (∑ s : Fin q → G, ∑ x ∈ sift A C s, ∑ y ∈ sift A D s, f s x y) =
      ∑ x ∈ C, ∑ y ∈ D, ∑ s ∈ Fintype.piFinset (fun _ : Fin q => shared A x y), f s x y := by
  classical
  let box (x y : G) := Fintype.piFinset (fun _ : Fin q => shared A x y)
  have pair (s : Fin q → G) :
      (∑ x ∈ sift A C s, ∑ y ∈ sift A D s, f s x y) =
        ∑ x ∈ C, ∑ y ∈ D, if s ∈ box x y then f s x y else 0 := by
    rw [sift, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ∀ j, x-s j ∈ A
    · rw [if_pos hx, sift, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      simp [box, Fintype.mem_piFinset, shared, hx]
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro y _
      apply if_neg
      intro hs
      exact hx fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hs j)).2.1
  simp_rw [pair]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_ite_mem]
  simp [box]

/-- Counting form of the weighted sifting identity on actual finite sets. -/
theorem tuple_count (q : ℕ) (A C D : Finset G) (f : G → G → ℝ) :
    (∑ s : Fin q → G, ∑ x ∈ sift A C s, ∑ y ∈ sift A D s, f x y) =
      ∑ x ∈ C, ∑ y ∈ D, ((shared A x y).card : ℝ)^q * f x y := by
  simpa [Fintype.card_piFinset] using tuple_disintegrate q A C D (fun _ => f)

/-- Reflect only the additional shared coordinate. Its raw multiplicity
is unchanged, although the two separate overlap densities can change. -/
theorem shared_reflection (A : Finset G) (x y : G) :
    (shared A x y).card = ((univ : Finset G).filter (fun t => t-x ∈ A ∧ t-y ∈ A)).card := by
  have sx (t : G) : x+y-t-x = y-t := by abel
  have sy (t : G) : x+y-t-y = x-t := by abel
  have rx (t : G) : x-(x+y-t) = t-y := by abel
  have ry (t : G) : y-(x+y-t) = t-x := by abel
  apply Finset.card_bij (fun t _ => x+y-t)
  · intro t ht
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [sx,sy] using And.intro hr hl⟩
  · intro t _ u _ h
    exact (Equiv.subLeft (x+y)).injective h
  · intro t ht
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp ht).2
    exact ⟨x+y-t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa only [rx,ry] using And.intro hr hl⟩, by abel⟩

end Tuples

/-- In the collision law the two normalizing densities cancel. The third
overlap must be averaged under that law, not under independent shifts. -/
theorem collision_tail {ι κ : Type*} (I : Finset ι) (V : Finset κ)
    (p q : ι → ℝ) (u v : ι → κ → ℝ) {a z H : ℝ} (ha : 0 < a) (hz : 0 < z)
    (hp : ∀ i ∈ I, 0 < p i) (hq : ∀ i ∈ I, 0 < q i) :
    (∑ i ∈ I, (p i*q i/z) *
      ∑ y ∈ V, max (u i y/(a*p i)-H) 0 * (v i y/(a*q i))) =
    (∑ y ∈ V, ∑ i ∈ I, max (u i y-H*a*p i) 0 * v i y)/(z*a^2) := by
  have pospart (i : ι) (hi : i ∈ I) (y : κ) :
      max (u i y/(a*p i)-H) 0 = max (u i y-H*a*p i) 0 / (a*p i) := by
    rw [← max_div_div_right (mul_nonneg ha.le (hp i hi).le) _ _, zero_div]
    congr 1
    field_simp [ne_of_gt ha, ne_of_gt (hp i hi)]
  rw [Finset.sum_comm (s := V), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [pospart i hi y]
  field_simp [ne_of_gt ha, ne_of_gt hz, ne_of_gt (hp i hi), ne_of_gt (hq i hi)]

theorem planted_tail {ι : Type*} (I : Finset ι) (g₁ g₂ : ι → ℝ)
    {N w v h₁ h₂ A D₁ D₂ H : ℝ} (hN : 0 < N) (ha : 0 < A)
    (hd₁ : 0 < D₁) (hd₂ : 0 < D₂) (hv : 0 ≤ v)
    (nn : ∀ i ∈ I, 0 ≤ g₂ i) {z : ι} (hz : z ∈ I)
    (first : g₁ z = N*h₁/(A*D₁)) (second : g₂ z = N*h₂/(A*D₂))
    (f₁ : w*D₁ ≤ h₁) (f₂ : v*D₂ ≤ h₂) (big : 2*H*A ≤ w*N) :
    w*v*N /(2*A^2) ≤ (∑ i ∈ I, max (g₁ i - H) 0 * g₂ i)/N := by
  have lo₁ : w*N/A ≤ g₁ z := by
    rw [first, div_le_div_iff₀ ha (mul_pos ha hd₁)]
    have h := mul_le_mul_of_nonneg_left f₁ (mul_nonneg hN.le ha.le)
    linarith only [h]
  have lo₂ : v*N/A ≤ g₂ z := by
    rw [second, div_le_div_iff₀ ha (mul_pos ha hd₂)]
    have h := mul_le_mul_of_nonneg_left f₂ (mul_nonneg hN.le ha.le)
    linarith only [h]
  have cap : w*N/(2*A) ≤ max (g₁ z-H) 0 := by
    have b : H ≤ (w*N/A)/2 := by rw [le_div_iff₀ (by norm_num), le_div_iff₀ ha]; linarith only [big]
    rw [show 2*A=A*2 by ring, ← div_div]
    exact le_trans (by linarith only [b,lo₁] : (w*N/A)/2 ≤ g₁ z-H) (le_max_left _ _)
  have prod := mul_le_mul cap lo₂ (by positivity) (le_max_right _ _)
  have single := Finset.single_le_sum (f := fun i => max (g₁ i-H) 0*g₂ i)
    (fun i hi => mul_nonneg (le_max_right _ _) (nn i hi)) hz
  rw [le_div_iff₀ hN]
  calc
    _ = (w*N/(2*A))*(v*N/A) := by field_simp
    _ ≤ _ := prod
    _ ≤ _ := single

/-- Probability budget for the two reciprocal size tests, sifting failure,
and cross-tail. No independence of the four tests is assumed. -/
theorem select_witness {ι : Type*} (I : Finset ι) (prob a b bad tail : ι → ℝ)
    (mass : ∑ i ∈ I, prob i = 1) (hp : ∀ i ∈ I, 0 ≤ prob i)
    (nonneg : ∀ i ∈ I, 0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ bad i ∧ 0 ≤ tail i)
    (ha : (∑ i ∈ I, prob i*a i) ≤ 1/4)
    (hb : (∑ i ∈ I, prob i*b i) ≤ 1/4)
    (hbad : (∑ i ∈ I, prob i*bad i) ≤ 1/4)
    (htail : (∑ i ∈ I, prob i*tail i) ≤ 1/8) :
    ∃ i ∈ I, 0 < prob i ∧ a i ≤ 1 ∧ b i ≤ 1 ∧ bad i ≤ 1 ∧ tail i ≤ 1 := by
  have hs : (∑ i ∈ I, prob i*(a i+b i+bad i+tail i)) < ∑ i ∈ I, prob i := by
    simp only [mul_add, Finset.sum_add_distrib, mass]
    linarith
  obtain ⟨i,hi,hlt⟩ := Finset.exists_lt_of_sum_lt hs
  have hpi : 0 < prob i := by
    rcases (hp i hi).eq_or_lt with h | h
    · simp [← h] at hlt
    · exact h
  have h1 : a i+b i+bad i+tail i < 1 := by
    apply (mul_lt_mul_iff_right₀ hpi).mp
    simpa using hlt
  obtain ⟨h₁,h₂,h₃,h₄⟩ := nonneg i hi
  exact ⟨i,hi,hpi,by linarith,by linarith,by linarith,by linarith⟩

/-- Cap the contribution of an endpoint pair at its required height before
charging lost completions. A few high-codegree pairs need not pay their raw tail. -/
theorem protected_hit {ι : Type*} (I G : Finset ι) (sub : G ⊆ I) (w h loss : ι → ℝ)
    {H bad crowd : ℝ} (hH : 0 ≤ H) (hw : ∀ i ∈ I, 0 ≤ w i) (hh : ∀ i ∈ I, 0 ≤ h i)
    (hl : ∀ i ∈ I, loss i ≤ 1) (good : ∀ i ∈ G, H ≤ h i)
    (mass : 1-bad ≤ ∑ i ∈ G, w i) (spent : (∑ i ∈ G, w i*loss i) ≤ crowd) :
    (1-bad-crowd)*H ≤ ∑ i ∈ I, w i*(1-loss i)*h i := by
  calc
    _ ≤ ((∑ i ∈ G, w i) - ∑ i ∈ G, w i*loss i)*H :=
      mul_le_mul_of_nonneg_right (sub_le_sub mass spent) hH
    _ = ∑ i ∈ G, w i*(1-loss i)*H := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ ∑ i ∈ G, w i*(1-loss i)*h i := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (good i hi) (mul_nonneg (hw i (sub hi)) (sub_nonneg.mpr (hl i (sub hi))))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun i hi _ =>
      mul_nonneg (mul_nonneg (hw i hi) (sub_nonneg.mpr (hl i hi))) (hh i hi)

/-- The mean of the top slice is witnessed by a two-incidence count;
the cardinality of the slice need only meet the hereditary sifting cutoff. -/
theorem productive_columns {ι : Type*} [DecidableEq ι] (D S : Finset ι) (sub : S ⊆ D)
    (r : ι → ℝ) {θ : ℝ} (hr : ∀ i ∈ D, 0 ≤ r i ∧ r i ≤ 1)
    (mean : (∑ i ∈ S, r i) = S.card*θ) (rest : ∀ i ∈ D \ S, r i ≤ θ) :
    (∑ i ∈ D, r i^2) ≤ θ*((∑ i ∈ D, r i) + S.card*(1-θ)) := by
  have low := Finset.sum_le_sum (s := D \ S) fun i hi =>
    mul_le_mul_of_nonneg_right (rest i hi) (hr i (Finset.mem_sdiff.mp hi).1).1
  have high := Finset.sum_le_sum (s := S) fun i hi =>
    mul_le_mul_of_nonneg_right (hr i (sub hi)).2 (hr i (sub hi)).1
  simp only [← sq, one_mul, ← Finset.mul_sum] at low high
  have decomp := Finset.sum_sdiff (f := r) sub
  rw [← Finset.sum_sdiff (f := fun i => r i^2) sub]
  rw [← decomp, mean]
  linarith only [low,high,mean]

/-- On a heavy common-overlap tail, refine both witnesses by one *same*
shift, discarding low second overlaps and children that spoil the level test. -/
theorem spike_refinement {ι : Type*} (I : Finset ι) (w f g bad : ι → ℝ)
    {H Q B : ℝ} (hH : 0 ≤ H) (hQ : 0 ≤ Q) (hB : 0 < B)
    (nn : ∀ i ∈ I, 0 ≤ w i ∧ 0 ≤ f i ∧ 0 ≤ g i ∧ 0 ≤ bad i) :
    (∑ i ∈ I, w i*max (f i-H) 0*g i) ≤
      Q*(∑ i ∈ I, w i*f i) + (∑ i ∈ I, w i*f i*g i*bad i)/B +
      ∑ i ∈ I with H < f i ∧ Q ≤ g i ∧ bad i ≤ B, w i*f i*g i := by
  classical
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hw,hf,hg,hbad⟩ := nn i hi
  have pos : 0 ≤ w i*f i*g i := by positivity
  have cut : w i*max (f i-H) 0*g i ≤ w i*f i*g i :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le (by linarith) hf) hw) hg
  have qpos : 0 ≤ Q*(w i*f i) := by positivity
  have bpos : 0 ≤ w i*f i*g i*bad i/B := by positivity
  by_cases k : H < f i ∧ Q ≤ g i ∧ bad i ≤ B
  · rw [if_pos k]; linarith only [cut,qpos,bpos]
  · rw [if_neg k, add_zero]
    by_cases h : H < f i
    · by_cases j : Q ≤ g i
      · have hb : B < bad i := lt_of_not_ge (fun hb => k ⟨h,j,hb⟩)
        have hh : w i*f i*g i ≤ w i*f i*g i*bad i/B := (le_div_iff₀ hB).2
          (mul_le_mul_of_nonneg_left hb.le pos)
        linarith only [cut,hh,qpos]
      · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge j) (mul_nonneg hw hf)
        linarith only [cut,hh,bpos]
    · rw [max_eq_right (by linarith : f i-H ≤ 0), mul_zero, zero_mul]; positivity

theorem band_gain {δ h T z p C : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (hits : δ ≤ 2*h*p) (area : h^2*(T*z) ≤ C) (hTz : 0 ≤ T*z) :
    δ*h*T*z ≤ 2*C*p ∧ δ^2*(T*z) ≤ 4*C*p^2 := by
  have l := mul_le_mul_of_nonneg_right hits (mul_nonneg hh.le hTz)
  have r := mul_le_mul_of_nonneg_right area (show 0 ≤ 2*p by positivity)
  have l' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hits 2) hTz
  have r' := mul_le_mul_of_nonneg_right area (show 0 ≤ 4*p^2 by positivity)
  constructor <;> linarith only [l,r,l',r']

/-- A square-root sampling error costs only one power of a cap when the
averaged hit is at most B/K. This converts the Bernstein estimate to a floor. -/
theorem floor_budget {R K η B : ℝ} (hK : 0 < K) (hη : 0 ≤ η) (small : K*R ≤ B) :
    K*(η/Real.sqrt K * Real.sqrt R + η^2/K) ≤ η*Real.sqrt B + η^2 := by
  have hk := Real.sqrt_pos.2 hK
  have hh := Real.sqrt_le_sqrt small
  rw [Real.sqrt_mul hK.le] at hh
  have h₁ := mul_le_mul_of_nonneg_left hh hη
  have he : K*(η/Real.sqrt K * Real.sqrt R + η^2/K) =
      η*(Real.sqrt K*Real.sqrt R) + η^2 := by
    calc
      _ = η*((K/Real.sqrt K)*Real.sqrt R) + η^2 := by
        field_simp [ne_of_gt hk, ne_of_gt hK]
      _ = _ := by rw [Real.div_sqrt]
  rw [he]; linarith only [h₁]

/-- Deterministic step of the rare-hit sampling argument: an averaged
standardized squared error suffices for the translated square-root test. -/
theorem rms_to_root {ι : Type*} (I : Finset ι) (w r s : ι → ℝ) {u e : ℝ}
    (hu : 0 < u) (he : 0 ≤ e) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hr : ∀ i ∈ I, 0 ≤ r i) (hs : ∀ i ∈ I, 0 ≤ s i) (mass : ∑ i ∈ I, w i = 1)
    (rms : (∑ i ∈ I, w i * ((s i-r i)^2/(r i+u))) ≤ e^2) :
    |Real.sqrt ((∑ i ∈ I, w i*s i)+u) - Real.sqrt ((∑ i ∈ I, w i*r i)+u)| ≤ e := by
  let R := ∑ i ∈ I, w i*r i
  let S := ∑ i ∈ I, w i*s i
  have R0 : 0 ≤ R := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hr i hi)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hs i hi)
  let P (i : ι) := Real.sqrt (w i)*(s i-r i)/Real.sqrt (r i+u)
  let Q (i : ι) := Real.sqrt (w i)*Real.sqrt (r i+u)
  have hden (i : ι) (hi : i ∈ I) : 0 < Real.sqrt (r i+u) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hr i hi) hu)
  have h₁ : ∑ i ∈ I, P i*Q i = S-R := by
    change _ = (∑ i ∈ I, w i*s i) - ∑ i ∈ I, w i*r i
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi
    dsimp [P,Q]
    calc
      _ = Real.sqrt (w i)^2*(s i-r i) := by field_simp [ne_of_gt (hden i hi)]
      _ = _ := by rw [Real.sq_sqrt (hw i hi)]; ring
  have h₂ : (∑ i ∈ I, P i^2) ≤ e^2 := by
    apply le_trans _ rms
    apply Finset.sum_le_sum; intro i hi
    simp only [P, div_pow, mul_pow, Real.sq_sqrt (hw i hi),
      Real.sq_sqrt (add_nonneg (hr i hi) hu.le)]
    rw [mul_div_assoc]
  have h₃ : ∑ i ∈ I, Q i^2 = R+u := by
    calc
      _ = ∑ i ∈ I, w i*(r i+u) := Finset.sum_congr rfl fun i hi => by
        simp only [Q,mul_pow,Real.sq_sqrt (hw i hi),Real.sq_sqrt (add_nonneg (hr i hi) hu.le)]
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul, R]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq I P Q
  rw [h₁,h₃] at cs
  have diff := cs.trans (mul_le_mul_of_nonneg_right h₂ (add_nonneg R0 hu.le))
  let A := Real.sqrt (S+u)
  let B := Real.sqrt (R+u)
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have B0 : 0 < B := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos R0 hu)
  have A2 : A^2 = S+u := Real.sq_sqrt (add_nonneg S0 hu.le)
  have B2 : B^2 = R+u := Real.sq_sqrt (add_nonneg R0 hu.le)
  have factor : (A-B)*(A+B) = S-R := by linarith only [A2,B2]
  have hbound : |S-R| ≤ e*B := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg he B0.le)).mp <| by
    rw [sq_abs,mul_pow,B2]; exact diff
  rw [← factor, abs_mul, abs_of_nonneg (add_nonneg A0 B0.le)] at hbound
  exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (by linarith : B ≤ A+B)
    (abs_nonneg (A-B))).trans hbound) B0

/-- A common empirical approximation is needed for all the differences:
tracking sqrt(R+floor) prevents a second linear-in-cap loss during chaining. -/
theorem floor_chain (R : ℕ → ℝ) {u e : ℝ} (k : ℕ)
    (step : ∀ i < k, |Real.sqrt (R (i+1)+u) - Real.sqrt (R i+u)| ≤ e) :
    |Real.sqrt (R k+u) - Real.sqrt (R 0+u)| ≤ k*e := by
  induction k with
  | zero => simp
  | succ k ih =>
    have last := step k (by omega)
    have prev := ih (fun i hi => step i (by omega))
    have h := abs_add_le (Real.sqrt (R (k+1)+u)-Real.sqrt (R k+u))
      (Real.sqrt (R k+u)-Real.sqrt (R 0+u))
    rw [sub_add_sub_cancel] at h
    push_cast; linarith only [last, prev, h]

/-- Integrating the relative pointwise error against the second set costs
sqrt(the actual averaged hit), not the uniform bound one. -/
theorem average_floor {ι : Type*} (I : Finset ι) (w r s : ι → ℝ) {e M : ℝ}
    (he : 0 ≤ e) (hw : ∀ i ∈ I, 0 ≤ w i) (hr : ∀ i ∈ I, 0 ≤ r i)
    (mass : ∑ i ∈ I, w i = 1) (hm : ∑ i ∈ I, w i*r i ≤ M)
    (osc : ∀ i ∈ I, |s i-r i| ≤ e*Real.sqrt (r i)+e^2) :
    |(∑ i ∈ I, w i*s i) - ∑ i ∈ I, w i*r i| ≤ e*Real.sqrt M + e^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i)*Real.sqrt (r i))
  have h₁ (i : ι) (hi : i ∈ I) :
      Real.sqrt (w i)*(Real.sqrt (w i)*Real.sqrt (r i)) = w i*Real.sqrt (r i) := by
    rw [← mul_assoc,Real.mul_self_sqrt (hw i hi)]
  have h₂ : (∑ i ∈ I, Real.sqrt (w i)^2) = 1 := by
    rw [← mass]; exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have h₃ : (∑ i ∈ I, (Real.sqrt (w i)*Real.sqrt (r i))^2) = ∑ i ∈ I, w i*r i := by
    apply Finset.sum_congr rfl; intro i hi; rw [mul_pow,Real.sq_sqrt (hw i hi),Real.sq_sqrt (hr i hi)]
  rw [Finset.sum_congr rfl h₁, h₂, h₃, one_mul] at hh
  have jensen := Real.le_sqrt_of_sq_le (hh.trans hm)
  calc
    _ = |∑ i ∈ I, w i*(s i-r i)| := by simp only [mul_sub,Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ I, |w i*(s i-r i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, w i*(e*Real.sqrt (r i)+e^2) := Finset.sum_le_sum fun i hi => by
      rw [abs_mul, abs_of_nonneg (hw i hi)]; exact mul_le_mul_of_nonneg_left (osc i hi) (hw i hi)
    _ = e*(∑ i ∈ I, w i*Real.sqrt (r i)) + e^2 := by
      simp_rw [mul_add, show ∀ i, w i*(e*Real.sqrt (r i))=e*(w i*Real.sqrt (r i)) by intro i; ring]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,mass,one_mul]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left jensen he]

/-- If a long-enough step is paid with the phase-II fallback, its cost
per log gain has the same order as that of the adaptive cheap step. -/
theorem adaptive_rank_time {ι : Type*} (I : Finset ι) (r g : ι → ℝ) {P K C : ℝ}
    (hP : 0 < P) (hK : 0 < K) (hC : 0 ≤ C) (budget : ∑ i ∈ I, g i ≤ P)
    (price : ∀ i ∈ I, r i ≤ C*K*P^3*g i ∨ (r i ≤ C*P^4 ∧ P ≤ K*g i)) :
    (∑ i ∈ I, r i) ≤ C*K*P^4 := by
  have per (i : ι) (hi : i ∈ I) : r i ≤ C*K*P^3*g i := by
    rcases price i hi with h | ⟨h, inc⟩
    · exact h
    · have h' := mul_le_mul_of_nonneg_left inc (show 0 ≤ C*P^3 by positivity)
      linarith only [h,h']
  calc
    _ ≤ _ := Finset.sum_le_sum per
    _ = (C*K*P^3)*∑ i ∈ I, g i := (Finset.mul_sum ..).symm
    _ ≤ (C*K*P^3)*P := mul_le_mul_of_nonneg_left budget (by positivity)
    _ = _ := by ring

/-- Reuse the two-price bootstrap for a period set of log-density cost
`K P^3`. This cancels the last width logarithm, even for constant `K`. -/
theorem conditional_ledger {ι : Type*} (I : Finset ι) (r g : ι → ℝ) {P K C : ℝ}
    (hP : 2 ≤ P) (hK : 1 ≤ K) (hC : 0 ≤ C) (hg : ∀ i ∈ I, 0 ≤ g i)
    (budget : ∑ i ∈ I, g i ≤ P)
    (price : ∀ i ∈ I, r i ≤ C*P^2*Real.sqrt P*g i ∨ (r i ≤ C*K*P^3 ∧ Real.log P ≤ 2*g i)) :
    (∑ i ∈ I, r i)*Real.log P ≤ 2*C*K*P^4 := by
  have P0 : 0 < P := by linarith
  have K0 : 0 ≤ K := by linarith
  have hs := Real.sqrt_pos.2 P0
  have hlog := Real.log_nonneg (show 1 ≤ P by linarith)
  have hl := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt P0.le] at hl
  have logcap : Real.log P ≤ 2*Real.sqrt P := by linarith
  have per (i : ι) (hi : i ∈ I) : r i*Real.log P ≤ (2*C*K*P^3)*g i := by
    have gi := hg i hi
    rcases price i hi with h | ⟨h, inc⟩
    · have h₁ := mul_le_mul_of_nonneg_right h hlog
      have h₂ := mul_le_mul_of_nonneg_left logcap (show 0 ≤ C*P^2*Real.sqrt P*g i by positivity)
      have collapse : C*P^2*Real.sqrt P*g i*(2*Real.sqrt P) = 2*C*P^3*g i := by
        calc
          _ = 2*C*P^2*g i*(Real.sqrt P)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt P0.le]; ring
      have h₃ := mul_le_mul_of_nonneg_left hK (show 0 ≤ 2*C*P^3*g i by positivity)
      linarith only [h₁,h₂,collapse,h₃]
    · have h₁ := mul_le_mul_of_nonneg_right h hlog
      have h₂ := mul_le_mul_of_nonneg_left inc (show 0 ≤ C*K*P^3 by positivity)
      linarith only [h₁,h₂]
  calc
    _ = ∑ i ∈ I, r i*Real.log P := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum per
    _ = (2*C*K*P^3)*∑ i ∈ I, g i := (Finset.mul_sum ..).symm
    _ ≤ (2*C*K*P^3)*P := mul_le_mul_of_nonneg_left budget (by positivity)
    _ = _ := by ring

/-- The first comparable peak can be charged to the current averaging
entropy; earlier smoothing kernels need not occur in the returned Bohr set. -/
theorem comparable_peak (m : ℕ → ℝ) (J : ℕ) (lower : 2 ≤ m J)
    (enough : m 0 < 2*(2 : ℝ)^J) : ∃ i < J, m i ≤ 2*m (i+1) := by
  by_contra! h
  have cum (k : ℕ) (hk : k ≤ J) : (2 : ℝ)^k*m k ≤ m 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := mul_le_mul_of_nonneg_left (h k (by omega)).le (show 0 ≤ (2 : ℝ)^k by positivity)
      rw [pow_succ, mul_assoc]
      exact step.trans (ih (by omega))
  have last := mul_le_mul_of_nonneg_left lower (show 0 ≤ (2 : ℝ)^J by positivity)
  linarith only [cum J le_rfl,last,enough]

section Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]
open Erdos142Weighted

private theorem coeff_energy (f : G → ℝ) :
    (∑ χ, ‖coeff f χ‖^2) = 𝔼 y, f y^2 := by
  have repr (y : G) : synth (coeff f) y = (f y : ℂ) := by
    have h := congrFun ((AddChar.complexBasis G).sum_repr (fun t => (f t : ℂ))) y
    simpa only [synth,coeff,Fintype.sum_apply,Pi.smul_apply,AddChar.complexBasis_apply,
      smul_eq_mul] using h
  simpa only [repr, Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    (parseval_synth (coeff f)).symm

/-- The bounded test itself, not just the original correlation, has a
small Fourier budget. This lets repeated smoothing preserve the same cap. -/
theorem clipped_fourier_budget (g h φ : G → ℝ) (z : AddChar G ℂ → ℂ) {K T : ℝ}
    (hK : 0 < K) (hT : 0 < T) (clip : ∀ y, 0 ≤ φ y ∧ K*T*φ y ≤ g y)
    (eg : (𝔼 y, g y^2) ≤ 256*T) (eh : (𝔼 y, h y^2) ≤ 256*T)
    (damping : ∀ χ, ‖z χ‖ ≤ ‖coeff h χ‖) :
    K * (∑ χ, ‖z χ‖ * ‖coeff φ χ‖) ≤ 256 := by
  have eφ : (K*T)^2*(∑ χ, ‖coeff φ χ‖^2) ≤ 256*T := by
    rw [coeff_energy, Finset.mul_expect]
    apply le_trans _ eg
    simp only [Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro y _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hK.le hT.le) (clip y).1) (clip y).2 _
  have ez : (∑ χ, ‖z χ‖^2) ≤ 256*T := by
    rw [← coeff_energy] at eh
    exact (Finset.sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (damping χ) 2).trans eh
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (AddChar G ℂ))
    (fun χ => ‖z χ‖) (fun χ => ‖coeff φ χ‖)
  have h₁ := mul_le_mul_of_nonneg_left cs (sq_nonneg (K*T))
  have h₂ := mul_le_mul ez eφ (by positivity) (show 0 ≤ 256*T by positivity)
  let Z := ∑ χ, ‖z χ‖*‖coeff φ χ‖
  have hs : ((K*Z)*T)^2 ≤ (256*T)^2 := by dsimp [Z]; linarith only [h₁,h₂]
  have hpos : 0 ≤ (K*Z)*T := by dsimp [Z]; positivity
  exact le_of_mul_le_mul_right ((sq_le_sq₀ hpos (by positivity)).mp hs) hT

end Fourier

end Erdos142Adaptive
