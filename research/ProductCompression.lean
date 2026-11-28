import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace Erdos142Product

private theorem product_tail {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∏ i ∈ I, (1+w i)) - 1 ≤ (∏ i ∈ I, (1+w i)) * ∑ i ∈ I, w i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hS (i : ι) (hi : i ∈ S) := hw i (Finset.mem_insert_of_mem hi)
    have h0 := hw j (Finset.mem_insert_self _ _)
    have hprod : 1 ≤ ∏ i ∈ S, (1+w i) := calc
      _ = ∏ _i ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun i hi => by linarith [hS i hi]
    have hsum : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hS
    have hmul := mul_le_mul_of_nonneg_left (ih hS) (by linarith : 0 ≤ 1+w j)
    have h₁ := mul_le_mul_of_nonneg_right hprod h0
    have h₂ : 0 ≤ w j ^ 2 * ∏ i ∈ S, (1+w i) := mul_nonneg (sq_nonneg _) (by linarith)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    linarith only [hmul,h₁,h₂]

/-- If the weight of each ternary mode factors by support, keep coordinates
above a threshold in sqrt(weight). The mass guarantee is for their whole span. -/
theorem retain_coordinates {ι : Type*} (D : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ D, 0 ≤ y i) {s : ℝ} (hs : 0 ≤ s) :
    ∃ I ⊆ D, I.card*s ≤ ∑ i ∈ D, y i ∧
      (∏ i ∈ D, (1+2*y i^2)) - (∏ i ∈ I, (1+2*y i^2)) ≤
        (∏ i ∈ D, (1+2*y i^2)) * (2*s*∑ i ∈ D, y i) := by
  classical
  let I := D.filter (fun i => s ≤ y i)
  let O := D \ I
  have sub : I ⊆ D := Finset.filter_subset _ _
  have subO : O ⊆ D := Finset.sdiff_subset
  have bound (T : Finset ι) (hT : T ⊆ D) :
      ∑ i ∈ T, y i ≤ ∑ i ∈ D, y i :=
    Finset.sum_le_sum_of_subset_of_nonneg hT fun i hi _ => hy i hi
  refine ⟨I, sub, ?_, ?_⟩
  · have H := Finset.sum_le_sum (s := I) (f := fun _ => s) (g := y)
      fun i hi => (Finset.mem_filter.mp hi).2
    simpa using H.trans (bound I sub)
  · have low (i : ι) (hi : i ∈ O) : y i ≤ s := by
      have h := Finset.mem_sdiff.mp hi
      by_contra! hc; exact h.2 (Finset.mem_filter.mpr ⟨h.1,hc.le⟩)
    have tail : ∑ i ∈ O, 2*y i^2 ≤ 2*s*∑ i ∈ D, y i := calc
      _ ≤ ∑ i ∈ O, 2*s*y i := Finset.sum_le_sum fun i hi => by
        have h := mul_le_mul_of_nonneg_right (low i hi) (hy i (subO hi))
        linarith only [h]
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound O subO) (by positivity)
    let P (U : Finset ι) := ∏ i ∈ U, (1+2*y i^2)
    have hP (U : Finset ι) : 0 ≤ P U := Finset.prod_nonneg (fun _ _ => by positivity)
    have he : P O*P I=P D := Finset.prod_sdiff sub
    have htail := product_tail O (fun i => 2*y i^2) (fun _ _ => by positivity)
    change P O - 1 ≤ P O * ∑ i ∈ O, 2*y i^2 at htail
    change P D - P I ≤ P D*(2*s*∑ i ∈ D, y i)
    calc
      _ = (P O-1)*P I := by rw [← he]; ring
      _ ≤ (P O*(∑ i ∈ O, 2*y i^2))*P I := mul_le_mul_of_nonneg_right htail (hP I)
      _ = P D*(∑ i ∈ O, 2*y i^2) := by rw [← he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left tail (hP D)

/-- Budget for sqrt(mode-weight) from the three individual marginal energy budgets. -/
theorem root_budget {ι : Type*} (D : Finset ι) (a b c : ι → ℝ)
    (ha : ∀ i ∈ D, 0 ≤ b i*c i) :
    (∑ i ∈ D, a i*Real.sqrt (b i*c i))^4 ≤
      (∑ i ∈ D, a i^2)^2 * ((∑ i ∈ D, b i^2)*(∑ i ∈ D, c i^2)) := by
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq D a (fun i => Real.sqrt (b i*c i))
  have hbc : (∑ i ∈ D, Real.sqrt (b i*c i)^2) = ∑ i ∈ D, b i*c i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
  rw [hbc] at h₁
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq D b c
  have h₃ := (sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans h₁)).2 h₁
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (∑ i ∈ D, a i^2))
  linarith only [h₃,h₄]

theorem cubic_product_capture {ι : Type*} (D : Finset ι) (a b c : ι → ℝ)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (ha : ∀ i ∈ D, 0 ≤ a i)
    (hbc : ∀ i ∈ D, 0 ≤ b i*c i)
    (A : (∑ i ∈ D, a i^2) ≤ L) (B : (∑ i ∈ D, b i^2) ≤ L^2) (C : (∑ i ∈ D, c i^2) ≤ L^2) :
    ∃ I ⊆ D, I.card*ε ≤ 2*L^3 ∧
      (∏ i ∈ D, (1+2*(a i)^2*(b i*c i))) - (∏ i ∈ I, (1+2*(a i)^2*(b i*c i))) ≤
      (∏ i ∈ D, (1+2*(a i)^2*(b i*c i))) * ε := by
  let y (i : ι) := a i*Real.sqrt (b i*c i)
  let S := ∑ i ∈ D, y i
  have hy (i : ι) (hi : i ∈ D) : 0 ≤ y i := mul_nonneg (ha i hi) (Real.sqrt_nonneg _)
  have hs : 0 ≤ S := Finset.sum_nonneg hy
  have hs4 : S^4 ≤ (L^3)^2 := calc
    _ ≤ _ := root_budget D a b c hbc
    _ ≤ (L^2) * (L^2*L^2) := mul_le_mul
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) A 2)
      (mul_le_mul B C (by positivity) (sq_nonneg L)) (by positivity) (sq_nonneg L)
    _ = _ := by ring
  have hs2 : S^2 ≤ L^3 := (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp (by linarith only [hs4])
  let U := Real.sqrt (L^3)
  have hU : 0 < U := Real.sqrt_pos.2 (by positivity)
  have U2 : U^2 = L^3 := Real.sq_sqrt (by positivity)
  have hSU : S ≤ U := (sq_le_sq₀ hs hU.le).mp (U2 ▸ hs2)
  let s := ε/(2*U)
  have conv (J : Finset ι) (sub : J ⊆ D) :
      (∏ i ∈ J, (1+2*(y i)^2)) = ∏ i ∈ J, (1+2*(a i)^2*(b i*c i)) := by
    apply Finset.prod_congr rfl
    intro i hi; simp only [y, mul_pow, Real.sq_sqrt (hbc i (sub hi))]; ring
  obtain ⟨I, sub, hcount, htail⟩ := retain_coordinates D y hy (s := s) (by dsimp [s]; positivity)
  have eq : s*(2*U)=ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨I, sub, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right (hcount.trans hSU) (show 0 ≤ 2*U by positivity)
    rw [← eq, ← mul_assoc]; linarith only [hh,U2]
  · rw [conv D Subset.rfl, conv I sub] at htail
    have htail' : 2*s*S ≤ ε := by
      have hh := mul_le_mul_of_nonneg_left hSU (show 0 ≤ 2*s by dsimp [s]; positivity)
      linarith only [hh,eq]
    have hprod : 0 ≤ ∏ i ∈ D, (1+2*(a i)^2*(b i*c i)) :=
      Finset.prod_nonneg fun i hi => by have := hbc i hi; positivity
    exact htail.trans (mul_le_mul_of_nonneg_left htail' hprod)

end Erdos142Product
