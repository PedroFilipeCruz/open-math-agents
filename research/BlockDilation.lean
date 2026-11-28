import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos142Dilation

def blocks : Set ℕ := {x | ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j}

def hasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

noncomputable abbrev weight (A : Set ℕ) : ℕ → ℝ :=
  A.indicator fun n : ℕ ↦ (n : ℝ)⁻¹

theorem dilation_cover (n : ℕ) (hn : 0 < n) :
    ∃ m ∈ Finset.Icc 1 17, m * n ∈ blocks := by
  let L := 4 ^ Nat.log 4 n
  have hlo : L ≤ n := Nat.pow_log_le_self 4 hn.ne'
  have hhi : n < L * 4 := by
    simpa only [L, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
  let q := 16 * L / n
  have hq : q < 17 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  have hleft : 16 * L < (q + 1) * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self q)
  have hright : q * n ≤ 16 * L := Nat.div_mul_le_self _ _
  refine ⟨q + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos q, hq⟩, Nat.log 4 n + 1, ?_, ?_⟩
  · rw [pow_succ]
    change 4 * (L * 4) < (q + 1) * n
    omega
  · rw [pow_succ, Nat.succ_mul]
    change q * n + n ≤ 5 * (L * 4)
    omega

theorem pull_ap {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) {A : Set ℕ}
    (h : hasAP ((fun x : ℕ ↦ m * x) '' A) k) : hasAP A k := by
  obtain ⟨a, d, hd, ht⟩ := h
  obtain ⟨x, _, hx⟩ := ht 0 (by omega)
  obtain ⟨y, _, hy⟩ := ht 1 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx
  simp only [Nat.one_mul] at hy
  have hma : m ∣ a := ⟨x, hx.symm⟩
  have hmad : m ∣ a + d := ⟨y, hy.symm⟩
  have hmd : m ∣ d := by simpa using Nat.dvd_sub hmad hma
  obtain ⟨e, he⟩ := hmd
  refine ⟨x, e, Nat.pos_of_ne_zero (fun hz ↦ by simp [hz] at he; omega), ?_⟩
  intro i hi
  obtain ⟨z, hz, heq⟩ := ht i hi
  have heq' : m * z = m * (x + i * e) := by
    calc
      m * z = a + i * d := heq
      _ = m * (x + i * e) := by rw [← hx, he]; ring
  exact Nat.eq_of_mul_eq_mul_left hm heq' ▸ hz

theorem global_iff_on_blocks :
    (∀ A : Set ℕ, ¬ Summable (weight A) → ∀ k : ℕ, hasAP A k) ↔
    (∀ A : Set ℕ, A ⊆ blocks → ¬ Summable (weight A) →
      ∀ k : ℕ, 3 ≤ k → hasAP A k) := by
  classical
  refine ⟨fun h A _ hA k _ ↦ h A hA k, ?_⟩
  intro h A hA k
  let K := max 3 k
  suffices hasAP A K by
    obtain ⟨a, d, hd, ht⟩ := this
    exact ⟨a, d, hd, fun i hi ↦ ht i (lt_of_lt_of_le hi (le_max_right _ _))⟩
  by_contra hno
  let E (m : ℕ) := blocks ∩ ((fun x : ℕ ↦ m * x) '' A)
  let u (m n : ℕ) := (m : ℝ) * weight (E m) (m * n)
  have hu (m : ℕ) (hm : m ∈ Finset.Icc 1 17) : Summable (u m) := by
    have hm' : 0 < m := (Finset.mem_Icc.mp hm).1
    have hs : Summable (weight (E m)) := by
      by_contra hn
      obtain ⟨a, d, hd, ht⟩ := h (E m) (fun _ hx ↦ hx.1) hn K (le_max_left _ _)
      exact hno (pull_ap hm' (le_trans (by decide : 2 ≤ 3) (le_max_left _ _))
        ⟨a, d, hd, fun i hi ↦ (ht i hi).2⟩)
    exact (hs.comp_injective (fun _ _ he ↦ Nat.eq_of_mul_eq_mul_left hm' he)).mul_left _
  have hw (S : Set ℕ) (n : ℕ) : 0 ≤ weight S n := by
    by_cases hn : n ∈ S <;> simp [weight, Set.indicator, hn]
  have hu0 (m n : ℕ) : 0 ≤ u m n := mul_nonneg (Nat.cast_nonneg _) (hw _ _)
  apply hA
  apply Summable.of_nonneg_of_le (hw A) (f := fun n ↦ ∑ m ∈ Finset.Icc 1 17, u m n)
  · intro n
    by_cases hn : n ∈ A
    · rw [weight, Set.indicator_of_mem hn]
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · simpa using Finset.sum_nonneg (s := Finset.Icc 1 17) (fun m _ ↦ hu0 m 0)
      obtain ⟨m, hm, hmn⟩ := dilation_cover n hn'
      have hE : m * n ∈ E m := ⟨hmn, n, hn, rfl⟩
      calc
        (n : ℝ)⁻¹ = u m n := by
          have hm' : (m : ℝ) ≠ 0 := by
            exact_mod_cast (show m ≠ 0 by have := (Finset.mem_Icc.mp hm).1; omega)
          change _ = (m : ℝ) * (E m).indicator (fun z : ℕ ↦ (z : ℝ)⁻¹) (m * n)
          rw [Set.indicator_of_mem hE]
          rw [Nat.cast_mul, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hm', mul_one]
        _ ≤ _ := Finset.single_le_sum (fun j _ ↦ hu0 j n) hm
    · rw [weight, Set.indicator_of_notMem hn]
      exact Finset.sum_nonneg fun m _ ↦ hu0 m n
  · exact summable_sum hu

end Erdos142Dilation
