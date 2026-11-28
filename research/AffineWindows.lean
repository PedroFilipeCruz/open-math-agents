import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace Erdos142Windows

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def evalPair (x y : K) (h : x ≠ y) : K × K ≃ K × K where
  toFun g := (g.1 * x + g.2, g.1 * y + g.2)
  invFun z := ((z.1 - z.2) / (x - y), z.1 - (z.1 - z.2) / (x - y) * x)
  left_inv := by
    rintro ⟨u, v⟩
    have hu : (u * x + v - (u * y + v)) / (x - y) = u := by
      apply (div_eq_iff (sub_ne_zero.mpr h)).2
      ring
    exact Prod.ext hu (by dsimp; rw [hu]; ring)
  right_inv := by
    rintro ⟨s, t⟩
    apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr h] <;> ring

private theorem covariance (f : K → ℝ) (hf : ∑ z, f z = 0) (x y : K) :
    (∑ g : K × K, f (g.1 * x + g.2) * f (g.1 * y + g.2)) =
      if x = y then (Fintype.card K : ℝ) * ∑ z, f z ^ 2 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    rw [if_pos rfl, Fintype.sum_prod_type]
    have diag (u : K) : (∑ v, f (u * x + v) * f (u * x + v)) = ∑ z, f z ^ 2 := by
      simp only [sq]
      exact Equiv.sum_comp (Equiv.addLeft (u * x)) (fun z => f z * f z)
    simp [diag]
  · rw [if_neg h]
    calc
      _ = ∑ z : K × K, f z.1 * f z.2 :=
        (evalPair x y h).sum_comp (fun z => f z.1 * f z.2)
      _ = 0 := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, hf]

/-- Unnormalized energy over invertible affine changes of coordinates. -/
theorem affine_energy (f : K → ℝ) (hf : ∑ z, f z = 0) (T : Finset K) :
    (∑ u ∈ (univ : Finset K).erase 0, ∑ v : K, (∑ x ∈ T, f (u * x + v)) ^ 2) =
      (T.card : ℝ) * ((Fintype.card K : ℝ) - T.card) * ∑ z, f z ^ 2 := by
  classical
  have allSlopes :
      (∑ g : K × K, (∑ x ∈ T, f (g.1 * x + g.2)) ^ 2) =
        (T.card : ℝ) * (Fintype.card K : ℝ) * ∑ z, f z ^ 2 := by
    calc
      _ = ∑ x ∈ T, ∑ y ∈ T, ∑ g : K × K,
          f (g.1 * x + g.2) * f (g.1 * y + g.2) := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_comm]; simp only [mul_comm]
      _ = _ := by simp [covariance f hf, mul_assoc]
  rw [Fintype.sum_prod_type] at allSlopes
  have dropZero := Finset.sum_erase_add (univ : Finset K)
    (fun u => ∑ v : K, (∑ x ∈ T, f (u * x + v)) ^ 2) (mem_univ (0 : K))
  have zeroTerm : (∑ v : K, (∑ x ∈ T, f (0 * x + v)) ^ 2) =
      (T.card : ℝ) ^ 2 * ∑ z, f z ^ 2 := by
    simp [mul_pow, Finset.mul_sum]
  rw [zeroTerm, allSlopes] at dropZero
  linarith only [dropZero]

/-- One affine permutation balances every prescribed test whose joint energy fits the budget. -/
theorem simultaneous_windows (f : K → ℝ) (hf : ∑ z, f z = 0)
    (W : Finset (Finset K)) {t : ℝ} (ht : 0 < t)
    (budget : (∑ T ∈ W, (T.card : ℝ) * ((Fintype.card K : ℝ) - T.card)) *
        (∑ z, f z ^ 2) <
      (((univ : Finset K).erase 0).card : ℝ) * (Fintype.card K : ℝ) * t ^ 2) :
    ∃ u : K, u ≠ 0 ∧ ∃ v : K, ∀ T ∈ W, |∑ x ∈ T, f (u * x + v)| < t := by
  classical
  let U := (univ : Finset K).erase 0
  let e (u v : K) (T : Finset K) := (∑ x ∈ T, f (u * x + v)) ^ 2
  have joint : (∑ u ∈ U, ∑ v : K, ∑ T ∈ W, e u v T) =
      (∑ T ∈ W, (T.card : ℝ) * ((Fintype.card K : ℝ) - T.card)) *
        (∑ z, f z ^ 2) := by
    calc
      _ = ∑ u ∈ U, ∑ T ∈ W, ∑ v : K, e u v T :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ T ∈ W, ∑ u ∈ U, ∑ v : K, e u v T := Finset.sum_comm
      _ = _ := by simp only [U, e, affine_energy f hf, Finset.sum_mul]
  by_contra! h
  have bad : ∀ u ∈ U, ∀ v : K, t ^ 2 ≤ ∑ T ∈ W, e u v T := by
    intro u hu v
    obtain ⟨T, hT, hbad⟩ := h u (mem_erase.mp hu).1 v
    have hsq := (sq_le_sq₀ ht.le (abs_nonneg _)).2 hbad
    rw [sq_abs] at hsq
    exact hsq.trans (Finset.single_le_sum (f := e u v) (fun _ _ => sq_nonneg _) hT)
  have hle := Finset.sum_le_sum (s := U) fun u hu =>
    Finset.sum_le_sum (s := (univ : Finset K)) fun v _ => bad u hu v
  rw [joint] at hle
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hle
  exact (not_lt_of_ge hle) (by simpa [U, mul_assoc] using budget)

def hit (A : Finset K) (x : K) : ℝ := if x ∈ A then 1 else 0

omit [Field K] in
private theorem sum_hit (A : Finset K) : ∑ z, hit A z = (A.card : ℝ) := by
  classical
  unfold hit
  rw [Finset.sum_ite_mem]
  simp

omit [Field K] in
private theorem centered_energy (A : Finset K) {a : ℝ}
    (ha : (A.card : ℝ) = (Fintype.card K : ℝ) * a) :
    (∑ z, (hit A z - a) ^ 2) = A.card * (1 - a) := by
  have expand (z : K) : (hit A z - a) ^ 2 = hit A z - (2 * a) * hit A z + a ^ 2 := by
    have hsq : hit A z ^ 2 = hit A z := by by_cases hz : z ∈ A <;> simp [hit, hz]
    linarith only [hsq]
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_hit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha]
  ring

theorem simultaneous_counts (A : Finset K) {a : ℝ}
    (ha : (A.card : ℝ) = (Fintype.card K : ℝ) * a)
    (W : Finset (Finset K)) {t : ℝ} (ht : 0 < t)
    (budget : (∑ T ∈ W, (T.card : ℝ) * ((Fintype.card K : ℝ) - T.card)) *
        (A.card * (1 - a)) <
      (((univ : Finset K).erase 0).card : ℝ) * (Fintype.card K : ℝ) * t ^ 2) :
    ∃ u : K, u ≠ 0 ∧ ∃ v : K, ∀ T ∈ W,
      |(∑ x ∈ T, hit A (u * x + v)) - T.card * a| < t := by
  have hm : ∑ z, (hit A z - a) = 0 := by simp [Finset.sum_sub_distrib, sum_hit, ha]
  rw [← centered_energy A ha] at budget
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using
    simultaneous_windows (fun z => hit A z - a) hm W ht budget

private theorem tiled_sum (w : ℕ → ℝ) (h b k : ℕ) :
    (∑ n ∈ Ico (b * h) ((b + k) * h), w n) =
      ∑ i ∈ range k, ∑ n ∈ Ico ((b+i)*h) ((b+i+1)*h), w n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    apply (Finset.sum_Ico_consecutive w _ _).symm
    · exact Nat.mul_le_mul_right h (by omega)
    · exact Nat.mul_le_mul_right h (by omega)

/-- An arbitrary interval is contained in aligned tiles of total length at most `length + 2*h`. -/
theorem upper_from_tiles (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {h : ℕ} (hh : 0 < h)
    {J : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (tiles : ∀ j < J, (∑ n ∈ Ico (j*h) ((j+1)*h), w n) ≤ (h : ℝ) * c)
    (s len : ℕ) (hend : (s + len) / h < J) :
    (∑ n ∈ Ico s (s+len), w n) ≤ ((len : ℝ) + 2*h) * c := by
  let b := s / h
  let k := (s + len) / h + 1 - b
  have hdiv : b ≤ (s + len) / h := Nat.div_le_div_right (by omega)
  have hbk : b + k = (s + len) / h + 1 := by dsimp [k]; omega
  have hstart : b*h ≤ s := Nat.div_mul_le_self s h
  have hstop : s+len ≤ (b+k)*h := by
    rw [hbk, Nat.mul_comm]; exact (Nat.lt_mul_div_succ _ hh).le
  have hsize : k*h ≤ len + 2*h := by
    have h₁ := Nat.lt_mul_div_succ s hh
    have h₂ := Nat.div_mul_le_self (s+len) h
    have he := congrArg (fun z => z*h) hbk
    change (b+k)*h = ((s+len)/h+1)*h at he
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at he
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at h₁
    change s < b*h+h at h₁
    omega
  calc
    _ ≤ ∑ n ∈ Ico (b*h) ((b+k)*h), w n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hstart hstop)
        (fun i _ _ => hw i)
    _ = _ := tiled_sum w h b k
    _ ≤ ∑ _i ∈ range k, (h : ℝ)*c := Finset.sum_le_sum fun i hi =>
      tiles (b+i) (by have := Finset.mem_range.mp hi; omega)
    _ = ((k*h : ℕ) : ℝ)*c := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hc

theorem lower_from_tiles (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {h : ℕ} (hh : 0 < h)
    {J : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (tiles : ∀ j < J, (h : ℝ) * c ≤ ∑ n ∈ Ico (j*h) ((j+1)*h), w n)
    (s len : ℕ) (hlen : h ≤ len) (hend : (s + len) / h < J) :
    ((len : ℝ) - 2*h) * c ≤ ∑ n ∈ Ico s (s+len), w n := by
  let b := s / h + 1
  let k := (s+len) / h - b
  have hb₁ : s ≤ b*h := by simpa [b, Nat.mul_comm] using (Nat.lt_mul_div_succ s hh).le
  have hb₂ : b*h ≤ s+h := by
    dsimp [b]; rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self s h) h
  have hb : b ≤ (s+len)/h := (Nat.le_div_iff_mul_le hh).2 (by omega)
  have hbk : b+k = (s+len)/h := by dsimp [k]; omega
  have he : (b+k)*h ≤ s+len := by rw [hbk]; exact Nat.div_mul_le_self _ _
  have hsize : len ≤ k*h+2*h := by
    have hl := Nat.lt_mul_div_succ (s+len) hh
    rw [← hbk, Nat.mul_comm, Nat.add_mul, Nat.one_mul, Nat.add_mul] at hl
    omega
  calc
    _ ≤ ((k*h : ℕ) : ℝ) * c := by
      apply mul_le_mul_of_nonneg_right _ hc
      have hs : (len : ℝ) ≤ ((k*h : ℕ) : ℝ) + 2*h := by exact_mod_cast hsize
      linarith
    _ = ∑ _i ∈ range k, (h : ℝ)*c := by simp [mul_assoc]
    _ ≤ ∑ i ∈ range k, ∑ n ∈ Ico ((b+i)*h) ((b+i+1)*h), w n :=
      Finset.sum_le_sum fun i hi => tiles (b+i) (by have := Finset.mem_range.mp hi; omega)
    _ = _ := (tiled_sum w h b k).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hb₁ he)
      (fun i _ _ => hw i)

private def block {p : ℕ} (d : ZMod p) (h j : ℕ) : Finset (ZMod p) :=
  (range h).image (fun i => d * ((j*h+i : ℕ) : ZMod p))

private theorem block_inj {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {h : ℕ} (hp : h ≤ p) (j : ℕ) :
    Set.InjOn (fun i : ℕ => d * ((j*h+i : ℕ) : ZMod p)) ↑(range h) := by
  intro i hi k hk he
  have hcast := mul_left_cancel₀ hd he
  simp only [Nat.cast_add, add_right_inj] at hcast
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hp),
    ZMod.val_natCast_of_lt ((mem_range.mp hk).trans_le hp)] at hv

/-- One affine copy balances all offsets and lengths in a prescribed menu of modular directions.
Only the tile budget, not the number of offsets or lengths, enters the hypothesis. -/
theorem flat_directions {p : ℕ} [Fact p.Prime] (A D : Finset (ZMod p))
    (hD : ∀ d ∈ D, d ≠ 0) {h : ℕ} (hh : 0 < h) (hp : h ≤ p)
    {a δ : ℝ} (ha : (A.card : ℝ) = (p : ℝ) * a) (ha1 : a ≤ 1) (hδ : 0 < δ) (hδa : δ ≤ a)
    (budget : (D.card : ℝ) * ((2*p/h+1 : ℕ) : ℝ) *
        (h * ((p : ℝ) - h)) * (A.card * (1-a)) <
      ((p : ℝ) - 1) * p * ((h : ℝ)*δ)^2) :
    ∃ u : ZMod p, u ≠ 0 ∧ ∃ v : ZMod p, ∀ d ∈ D, ∀ x : ZMod p, ∀ len : ℕ,
      h ≤ len → len ≤ p →
      ((len : ℝ)-2*h)*(a-δ) ≤ ∑ i ∈ range len, hit A (u*(x+d*(i : ZMod p))+v) ∧
      (∑ i ∈ range len, hit A (u*(x+d*(i : ZMod p))+v)) ≤ ((len : ℝ)+2*h)*(a+δ) := by
  classical
  let J := 2*p/h+1
  let W := (D ×ˢ range J).image (fun z => block z.1 h z.2)
  have sizeBlock {d : ZMod p} (hd : d ≠ 0) (j : ℕ) : (block d h j).card = h := by
    rw [block, Finset.card_image_of_injOn (block_inj hd hp j), Finset.card_range]
  have sizeW : W.card ≤ D.card * J := by
    simpa [Finset.card_product] using (Finset.card_image_le (s := D ×ˢ range J)
      (f := fun z => block z.1 h z.2))
  have sizeW' : (W.card : ℝ) ≤ (D.card : ℝ) * J := by exact_mod_cast sizeW
  have win : ∀ T ∈ W, T.card = h := by
    intro T hT
    obtain ⟨⟨d,j⟩, hm, rfl⟩ := Finset.mem_image.mp hT
    exact sizeBlock (hD d (Finset.mem_product.mp hm).1) j
  have hsum : (∑ T ∈ W, (T.card : ℝ) * ((p : ℝ) - T.card)) =
      W.card * ((h : ℝ) * ((p : ℝ) - h)) := by
    calc
      _ = ∑ _T ∈ W, (h : ℝ)*((p : ℝ)-h) := Finset.sum_congr rfl fun T hT => by rw [win T hT]
      _ = _ := by simp
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hU : (((univ : Finset (ZMod p)).erase 0).card : ℝ) = (p : ℝ)-1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card, Nat.cast_sub hp1]; simp
  have hp' : (h : ℝ) ≤ p := by exact_mod_cast hp
  have cap : 0 ≤ ((h : ℝ)*((p : ℝ)-h)) * (A.card*(1-a)) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp'))
      (mul_nonneg (by positivity) (sub_nonneg.mpr ha1))
  obtain ⟨u, hu, v, good⟩ := simultaneous_counts A (a := a) (by simpa using ha) W
    (t := (h : ℝ)*δ) (mul_pos (by exact_mod_cast hh) hδ) (by
      rw [ZMod.card, hU, hsum, mul_assoc (W.card : ℝ)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right sizeW' cap)
        (by simpa [J, mul_assoc] using budget))
  refine ⟨u, hu, v, ?_⟩
  intro d hd x len hlen hlenp
  let s := (x/d).val
  let w (n : ℕ) := hit A (u * (d*(n : ZMod p)) + v)
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w, hit]; split <;> norm_num
  have hd0 := hD d hd
  have tiles (j : ℕ) (hj : j < J) :
      (h : ℝ)*(a-δ) ≤ ∑ n ∈ Ico (j*h) ((j+1)*h), w n ∧
      (∑ n ∈ Ico (j*h) ((j+1)*h), w n) ≤ (h : ℝ)*(a+δ) := by
    have hm : block d h j ∈ W := Finset.mem_image.mpr
      ⟨(d,j), Finset.mem_product.mpr ⟨hd, mem_range.mpr hj⟩, rfl⟩
    have hg := good _ hm
    have he : (∑ z ∈ block d h j, hit A (u*z+v)) = ∑ n ∈ Ico (j*h) ((j+1)*h), w n := by
      rw [block, Finset.sum_image (block_inj hd0 hp j), Finset.sum_Ico_eq_sum_range]
      simp [w, Nat.add_mul]
    rw [sizeBlock hd0, he, abs_lt] at hg
    constructor <;> linarith only [hg.1, hg.2]
  have hs : s < p := ZMod.val_lt _
  have hend : (s+len)/h < J := by
    have hdiv : (s+len)/h ≤ (2*p)/h := Nat.div_le_div_right (by omega)
    dsimp [J]; omega
  have hx : d * ((s : ℕ) : ZMod p) = x := by
    dsimp [s]; rw [ZMod.natCast_zmod_val]; field_simp
  have seg : (∑ n ∈ Ico s (s+len), w n) =
      ∑ i ∈ range len, hit A (u*(x+d*(i : ZMod p))+v) := by
    rw [Finset.sum_Ico_eq_sum_range]; simp [w, Nat.cast_add, mul_add, hx]
  rw [← seg]
  exact ⟨lower_from_tiles w hw hh (sub_nonneg.mpr hδa) (fun j hj => (tiles j hj).1)
           s len hlen hend,
    upper_from_tiles w hw hh (by linarith : 0 ≤ a+δ) (fun j hj => (tiles j hj).2)
      s len hend⟩

end Erdos142Windows
