import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import OAI.Combinatorics.Progressions.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos142Transfer

open Asymptotics Filter Real OAI.Erdos3

/-- Only this direction is needed. Truncation also handles `k = 2` using `l = 3`. -/
theorem maxCard_le_extremalNumber {k l : ℕ} (hk : 1 < k) (hkl : k ≤ l) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N ≤ extremalNumber l N := by
  classical
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  unfold extremalNumber
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, ?_⟩
  rintro ⟨a, d, hd, ht⟩
  let e : ℕ ↪ ℕ := ⟨fun i ↦ a + i * d, fun _ _ he ↦
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)⟩
  let T := (Finset.range k).map e
  have hsub : (T : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact ht i ((Finset.mem_range.mp hi).trans_le hkl)
  have hcard : T.card = k := by simp only [T, Finset.card_map, Finset.card_range]
  have hprog : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T, e]
    rfl
  have hle := hfree _ hsub hprog
  exact hk.not_ge (by exact_mod_cast hle)

theorem littleO_of_finite_estimate {f : ℕ → ℕ} {C c η : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hη : 0 < η)
    (h : ∀ N : ℕ, 3 ≤ N → (f N : ℝ) ≤
      C * N * exp (-c * (log (log N)) ^ (1 + η))) :
    (fun N ↦ (f N : ℝ)) =o[atTop] (fun N : ℕ ↦ N / (N : ℝ).log) := by
  let L (n : ℕ) := log (n : ℝ)
  let X (n : ℕ) := log (L n)
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX : Tendsto X atTop atTop := tendsto_log_atTop.comp hL
  have hP : Tendsto (fun n ↦ X n ^ η) atTop atTop := (tendsto_rpow_atTop hη).comp hX
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 3, hL.eventually_gt_atTop 0, hX.eventually_gt_atTop 0,
    hP.eventually_ge_atTop (2 / c), hL.eventually_ge_atTop (C / ε)] with n hn hl hx hp hε'
  have hgain : 2 * X n ≤ c * X n ^ (1 + η) := by
    rw [rpow_add hx, rpow_one]
    have h2 := (div_le_iff₀ hc).mp hp
    calc
      2 * X n ≤ (X n ^ η * c) * X n := mul_le_mul_of_nonneg_right h2 hx.le
      _ = _ := by ring
  have he : exp (-c * X n ^ (1 + η)) ≤ (L n)⁻¹ * (L n)⁻¹ := by
    calc
      _ ≤ exp (-(X n) + -(X n)) := exp_le_exp.mpr (by linarith only [hgain])
      _ = _ := by rw [exp_add, exp_neg, show X n = log (L n) from rfl, exp_log hl]
  have hsmall : C / L n ≤ ε := (div_le_iff₀ hl).mpr (by
    simpa [mul_comm] using (div_le_iff₀ hε).mp hε')
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hl.le)]
  calc
    (f n : ℝ) ≤ C * n * exp (-c * X n ^ (1 + η)) := h n hn
    _ ≤ C * n * ((L n)⁻¹ * (L n)⁻¹) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hC.le (Nat.cast_nonneg _))
    _ = (C / L n) * (n / L n) := by simp only [div_eq_mul_inv]; ring
    _ ≤ ε * (n / L n) := mul_le_mul_of_nonneg_right hsmall (div_nonneg (Nat.cast_nonneg _) hl.le)

theorem lower_of_quantitative (h : QuantitativeDensityTheorem) (k : ℕ) (hk : 1 < k) :
    (fun N ↦ (Set.IsAPOfLengthFree.maxCard k N : ℝ)) =o[atTop]
      (fun N : ℕ ↦ N / (N : ℝ).log) := by
  obtain ⟨C, c, η, hC, hc, hη, hb⟩ := h (max 3 k) (le_max_left _ _)
  apply littleO_of_finite_estimate hC hc hη
  intro N hN
  exact (Nat.cast_le.mpr (maxCard_le_extremalNumber hk (le_max_right 3 k) N)).trans (hb N hN)

end Erdos142Transfer
