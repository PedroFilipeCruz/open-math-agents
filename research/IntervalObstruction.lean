import AffineWindows
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Defs

open Finset

namespace Erdos142Windows

private theorem free_iff_midpoints (S : Set ℕ) : S.IsAPOfLengthFree 3 ↔ ThreeAPFree S := by
  constructor
  · intro h
    have forbid (a d : ℕ) (hd : 0 < d) (ha : a ∈ S) (hb : a+d ∈ S)
        (hc : a+2*d ∈ S) : False := by
      let T : Finset ℕ := {a, a+d, a+2*d}
      have hcard : T.card = 3 := by
        have h₁ : a ∉ ({a+d, a+2*d} : Finset ℕ) := by simp; omega
        have h₂ : a+d ∉ ({a+2*d} : Finset ℕ) := by simp; omega
        simp [T, Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂]
      have ht : (T : Set ℕ).IsAPOfLengthWith 3 a d := by
        constructor
        · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcard]; rfl
        · ext z
          change z ∈ T ↔ ∃ n : ℕ, ∃ _ : (n : ℕ∞) < 3, a+n•d = z
          simp only [T, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, by norm_num, by simp⟩
            · exact ⟨1, by norm_num, by simp⟩
            · exact ⟨2, by norm_num, by simp [two_mul]⟩
          · rintro ⟨n, hn, rfl⟩
            have hn' : n < 3 := by exact_mod_cast hn
            interval_cases n <;> simp [two_mul]
      have hs : (T : Set ℕ) ⊆ S := by
        intro z hz
        rcases (show z = a ∨ z = a+d ∨ z = a+2*d by simpa [T] using hz) with rfl | rfl | rfl
        exacts [ha, hb, hc]
      have bad := h _ hs ⟨a, d, ht⟩
      norm_num at bad
    intro x hx y hy z hz he
    by_contra hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine forbid x (y-x) (by omega) hx ?_ ?_
      · rwa [show x+(y-x)=y by omega]
      · rwa [show x+2*(y-x)=z by omega]
    · refine forbid z (y-z) (by omega) hz ?_ ?_
      · rwa [show z+(y-z)=y by omega]
      · rwa [show z+2*(y-z)=x by omega]
  · intro h T hsub ⟨a,d,ht⟩
    have member (i : ℕ) (hi : i < 3) : a+i*d ∈ S := by
      apply hsub; rw [ht.2]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have ha : a ∈ S := by simpa using member 0 (by decide)
    have hb : a+d ∈ S := by simpa using member 1 (by decide)
    have hc := member 2 (by decide)
    have eq := h ha hb hc (by omega)
    have hd : d = 0 := by omega
    subst d
    have hone : T = {a} := by
      rw [ht.2]; ext z
      constructor
      · rintro ⟨n, _, rfl⟩; simp
      · rintro rfl; exact ⟨0, by norm_num, by simp⟩
    have hcT := ht.1
    rw [hone] at hcT
    simp at hcT

theorem maxCard_three_eq_roth (n : ℕ) : Set.IsAPOfLengthFree.maxCard 3 n = rothNumberNat n := by
  have hI : Icc 1 n = Ico 1 (n+1) := by ext i; simp
  have hR : addRothNumber (Icc 1 n) = rothNumberNat n := by rw [hI, addRothNumber_Ico]; simp
  rw [Set.IsAPOfLengthFree.maxCard, ← hR]
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨T, hs, hc, hf⟩ := addRothNumber_spec (Icc 1 n)
    exact ⟨T, hs, (free_iff_midpoints _).2 hf, hc⟩
  · rintro _ ⟨T, hs, hf, rfl⟩
    exact ((free_iff_midpoints _).1 hf).le_addRothNumber hs

private theorem cyclic_seed {p : ℕ} [Fact p.Prime] :
    ∃ A : Finset (ZMod p), A.card = rothNumberNat ((p+1)/2) ∧
      (∀ z ∈ A, z.val < (p+1)/2) ∧ ThreeAPFree (A : Set (ZMod p)) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨S, hsub, hc, hf⟩ := rothNumberNat_spec ((p+1)/2)
  have low {x : ℕ} (hx : x ∈ S) : x < (p+1)/2 := Finset.mem_range.mp (hsub hx)
  have inj : Set.InjOn (fun i : ℕ => (i : ZMod p)) ↑S := by
    intro x hx y hy he
    have h₁ := low hx; have h₂ := low hy
    have hv := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (by omega : x < p), ZMod.val_natCast_of_lt (by omega : y < p)] at hv
  refine ⟨S.image (fun i : ℕ => (i : ZMod p)), (Finset.card_image_of_injOn inj).trans hc, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have h := low hi
    rwa [ZMod.val_natCast_of_lt (by omega : i < p)]
  intro x hx y hy z hz he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  have li := low hi; have lj := low hj; have lk := low hk
  have he' : ((i+k : ℕ) : ZMod p) = ((j+j : ℕ) : ZMod p) := by simpa using he
  have hv := congrArg ZMod.val he'
  rw [ZMod.val_natCast_of_lt (by omega : i+k < p), ZMod.val_natCast_of_lt (by omega : j+j < p)] at hv
  exact congrArg (fun n : ℕ => (n : ZMod p)) (hf hi hj hk hv)

private theorem interval_copy {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hf : ThreeAPFree (A : Set (ZMod p))) (u v : ZMod p) (hu : u ≠ 0) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 p ∧ (B : Set ℕ).IsAPOfLengthFree 3 ∧ B.card = A.card ∧
      ∀ n : ℕ, n < p → hit B (n+1) = hit A (u*(n : ZMod p)+v) := by
  classical
  let e := (Equiv.mulLeft₀ u hu).trans (Equiv.addRight v)
  let C := A.map e.symm.toEmbedding
  have memC (z : ZMod p) : z ∈ C ↔ u*z+v ∈ A := Finset.mem_map_equiv
  have cf : ThreeAPFree (C : Set (ZMod p)) := by
    intro x hx y hy z hz he
    apply (Equiv.injective e)
    change u*x+v = u*y+v
    apply hf ((memC x).1 hx) ((memC y).1 hy) ((memC z).1 hz)
    calc
      _ = u*(x+z)+(v+v) := by ring
      _ = _ := by rw [he]; ring
  let lift (z : ZMod p) := z.val+1
  let B := C.image lift
  have hi : Function.Injective lift := fun x y h => ZMod.val_injective p (Nat.add_right_cancel h)
  refine ⟨B, ?_, (free_iff_midpoints _).2 ?_, (Finset.card_image_of_injOn hi.injOn).trans
    (Finset.card_map _), ?_⟩
  · intro n hn
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hn
    have := ZMod.val_lt z
    exact mem_Icc.mpr ⟨by dsimp [lift]; omega, by dsimp [lift]; omega⟩
  · intro x hx y hy z hz he
    obtain ⟨i, h₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, h₂, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, h₃, rfl⟩ := Finset.mem_image.mp hz
    change i.val+1+(k.val+1) = j.val+1+(j.val+1) at he
    have he' : i.val+k.val=j.val+j.val := by omega
    have hmod : i+k=j+j := by simpa using congrArg (fun n : ℕ => (n : ZMod p)) he'
    exact congrArg lift (cf h₁ h₂ h₃ hmod)
  · intro n hn
    have test : n+1 ∈ B ↔ u*(n : ZMod p)+v ∈ A := by
      rw [← memC]
      have eq : n+1 = lift (n : ZMod p) := by simp [lift, ZMod.val_natCast_of_lt hn]
      rw [eq]
      constructor
      · intro hx
        obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
        exact hi he ▸ hz
      · exact fun hz => Finset.mem_image_of_mem lift hz
    simp only [hit, test]

/-- In the true one-based interval, a set of at least half the extremal size can
be simultaneously balanced on *all* long ordinary arithmetic progressions. -/
theorem half_extremal_flat {p : ℕ} [Fact p.Prime] {M h : ℕ} (hM : 2 ≤ M)
    (hh : 0 < h) (hhM : h ≤ M) (hMp : M ≤ p)
    {a δ : ℝ} (ha : (Set.IsAPOfLengthFree.maxCard 3 ((p+1)/2) : ℝ) = p*a)
    (hδ : 0 < δ) (hδa : δ ≤ a)
    (budget : (((p-1)/(M-1) : ℕ) : ℝ) * ((2*p/h+1 : ℕ) : ℝ) *
        (h * ((p : ℝ) - h)) * ((p*a) * (1-a)) <
      ((p : ℝ) - 1) * p * ((h : ℝ)*δ)^2) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 p ∧ (B : Set ℕ).IsAPOfLengthFree 3 ∧
      B.card = Set.IsAPOfLengthFree.maxCard 3 ((p+1)/2) ∧
      Set.IsAPOfLengthFree.maxCard 3 p ≤ 2*B.card ∧
      (∃ u v : ZMod p, u ≠ 0 ∧ ∀ b ∈ B, (u*((b-1 : ℕ) : ZMod p)+v).val < (p+1)/2) ∧
      ∀ s d len : ℕ, 0 < d → M ≤ len → s+(len-1)*d < p →
        ((len : ℝ)-2*h)*(a-δ) ≤ ∑ i ∈ range len, hit B (s+i*d+1) ∧
        (∑ i ∈ range len, hit B (s+i*d+1)) ≤ ((len : ℝ)+2*h)*(a+δ) := by
  classical
  obtain ⟨A, hcard, hloc, hfree⟩ := cyclic_seed (p := p)
  rw [maxCard_three_eq_roth] at ha
  have hA : (A.card : ℝ) = p*a := by rwa [hcard]
  have hAp : A.card ≤ p := by simpa using Finset.card_le_univ A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have ha1 : a ≤ 1 := by
    have hh' : (A.card : ℝ) ≤ p := by exact_mod_cast hAp
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
    nlinarith only [hA, hh', hp']
  let m := (p-1)/(M-1)
  have hm : m < p := (Nat.div_le_self _ _).trans_lt (by omega)
  let D := (Icc 1 m).image (fun n : ℕ => (n : ZMod p))
  have hD (d : ZMod p) (hd : d ∈ D) : d ≠ 0 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    intro he
    have eq := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at eq
    omega
  have hDc : D.card ≤ m := by
    simpa [D, Nat.card_Icc] using
      (Finset.card_image_le (s := Icc 1 m) (f := fun n : ℕ => (n : ZMod p)))
  have hp' : (h : ℝ) ≤ p := by exact_mod_cast hhM.trans hMp
  have mult : 0 ≤ (((2*p/h+1 : ℕ) : ℝ) * ((h : ℝ)*((p : ℝ)-h)) * (A.card*(1-a))) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hp')))
      (mul_nonneg (by positivity) (sub_nonneg.mpr ha1))
  have bound := mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ m by exact_mod_cast hDc) mult
  obtain ⟨u, hu, v, good⟩ := flat_directions A D hD hh (hhM.trans hMp) hA ha1 hδ hδa (by
    rw [← hA] at budget
    simpa [m, mul_assoc] using (lt_of_le_of_lt bound (by simpa [m, mul_assoc] using budget)))
  obtain ⟨B, hsub, hB, hsize, hhit⟩ := interval_copy A hfree u v hu
  have half : rothNumberNat p ≤ 2*rothNumberNat ((p+1)/2) := by
    calc
      _ ≤ rothNumberNat (((p+1)/2)+((p+1)/2)) := rothNumberNat.monotone (by omega)
      _ ≤ _ := (rothNumberNat_add_le _ _).trans (by omega)
  refine ⟨B, hsub, hB, by rw [hsize, hcard, maxCard_three_eq_roth],
    by rwa [maxCard_three_eq_roth, hsize, hcard], ⟨u, v, hu, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨blo,bhi⟩ := Finset.mem_Icc.mp (hsub hb)
    apply hloc
    by_contra hn
    have hhit' := hhit (b-1) (by omega)
    simp [hit, show b-1+1=b by omega, hb, hn] at hhit'
  intro s d len hd hlen he
  have hdle : d ≤ m := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < M-1)).2
    have hl := Nat.mul_le_mul_right d (by omega : M-1 ≤ len-1)
    rw [Nat.mul_comm d (M-1)]; omega
  have hdmem : (d : ZMod p) ∈ D := Finset.mem_image.mpr ⟨d, mem_Icc.mpr ⟨hd, hdle⟩, rfl⟩
  have hlenp : len ≤ p := by
    have hl := Nat.mul_le_mul_left (len-1) (show 1 ≤ d from hd)
    rw [Nat.mul_one] at hl; omega
  have seg : (∑ i ∈ range len, hit B (s+i*d+1)) =
      ∑ i ∈ range len, hit A (u*((s : ZMod p)+(d : ZMod p)*(i : ZMod p))+v) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hle := Nat.mul_le_mul_right d (show i ≤ len-1 by have := mem_range.mp hi; omega)
    rw [hhit (s+i*d) (by omega)]
    simp only [Nat.cast_add, Nat.cast_mul, mul_comm (i : ZMod p)]
  rw [seg]
  exact good d hdmem s len (hhM.trans hlen) hlenp

/-- A cubic size test suffices; `η` controls both the window error and the boundary loss. -/
theorem half_extremal_at_scale {p : ℕ} [Fact p.Prime] {M h : ℕ} (hM : 2 ≤ M)
    (hh : 0 < h) (hhM : h ≤ M) (hMp : M ≤ p) {a η : ℝ} (ha0 : 0 < a)
    (ha : (Set.IsAPOfLengthFree.maxCard 3 ((p+1)/2) : ℝ) = p*a)
    (hη : 0 < η) (hη1 : η ≤ 1) (htile : 2*(h : ℝ) ≤ η*M)
    (hscale : 6*(p : ℝ)^2 < a*η^2*M*(h : ℝ)^2) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 p ∧ (B : Set ℕ).IsAPOfLengthFree 3 ∧
      B.card = Set.IsAPOfLengthFree.maxCard 3 ((p+1)/2) ∧
      Set.IsAPOfLengthFree.maxCard 3 p ≤ 2*B.card ∧
      (∃ u v : ZMod p, u ≠ 0 ∧ ∀ b ∈ B, (u*((b-1 : ℕ) : ZMod p)+v).val < (p+1)/2) ∧
      ∀ s d len : ℕ, 0 < d → M ≤ len → s+(len-1)*d < p →
        (1-η)^2*a*len ≤ ∑ i ∈ range len, hit B (s+i*d+1) ∧
        (∑ i ∈ range len, hit B (s+i*d+1)) ≤ (1+η)^2*a*len := by
  let m := (p-1)/(M-1)
  let J := 2*p/h+1
  have hm : m*M ≤ 2*p := by
    have h₁ : m*(M-1) ≤ p-1 := Nat.div_mul_le_self _ _
    have h₂ := Nat.mul_le_mul_left m (show M ≤ (M-1)+(M-1) by omega)
    rw [Nat.mul_add] at h₂; omega
  have hj : J*h ≤ 3*p := by
    dsimp [J]; rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (2*p) h; omega
  have cross : ((m : ℝ)*J)*((M : ℝ)*h) ≤ 6*(p : ℝ)^2 := calc
    _ = ((m : ℝ)*M)*((J : ℝ)*h) := by ring
    _ ≤ (2*(p : ℝ))*(3*p) := by exact_mod_cast Nat.mul_le_mul hm hj
    _ = _ := by ring
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h0 : (0 : ℝ) < h := by exact_mod_cast hh
  have cost : (m : ℝ)*J < a*η^2*h := by
    by_contra! hbad
    have bad := mul_le_mul_of_nonneg_right hbad (mul_nonneg hM0.le h0.le)
    linarith only [bad, cross, hscale]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have nonneg : 0 ≤ (p : ℝ)-h := by exact_mod_cast (sub_nonneg_of_le (show (h : ℝ) ≤ p by exact_mod_cast hhM.trans hMp))
  have surf : ((p : ℝ)-h)*(1-a) ≤ p-1 := by
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hs := mul_le_mul_of_nonneg_left (show 1-a ≤ 1 by linarith) nonneg
    linarith only [hs, hh1]
  have budget :
      (m : ℝ)*J*(h*((p : ℝ)-h))*((p*a)*(1-a)) < ((p : ℝ)-1)*p*((h : ℝ)*(a*η))^2 := calc
    _ = ((m : ℝ)*J*h*p*a)*(((p : ℝ)-h)*(1-a)) := by ring
    _ ≤ ((m : ℝ)*J*h*p*a)*((p : ℝ)-1) :=
      mul_le_mul_of_nonneg_left surf (by positivity)
    _ = (((p : ℝ)-1)*p*(h*a))*((m : ℝ)*J) := by ring
    _ < (((p : ℝ)-1)*p*(h*a))*(a*η^2*h) :=
      mul_lt_mul_of_pos_left cost (by have := sub_pos.mpr hp1; positivity)
    _ = _ := by ring
  have hδa : a*η ≤ a := by simpa using mul_le_mul_of_nonneg_left hη1 ha0.le
  obtain ⟨B,hsub,hfree,hcard,hhalf,hloc,hflat⟩ :=
    half_extremal_flat hM hh hhM hMp ha (mul_pos ha0 hη) hδa budget
  refine ⟨B,hsub,hfree,hcard,hhalf,hloc,?_⟩
  intro s d len hd hlen he
  obtain ⟨lo,hi⟩ := hflat s d len hd hlen he
  have size := htile.trans (mul_le_mul_of_nonneg_left
    (show (M : ℝ) ≤ len by exact_mod_cast hlen) hη.le)
  constructor
  · calc
      _ = ((len : ℝ)*(1-η))*(a-a*η) := by ring
      _ ≤ ((len : ℝ)-2*h)*(a-a*η) :=
        mul_le_mul_of_nonneg_right (by linarith only [size]) (sub_nonneg.mpr hδa)
      _ ≤ _ := lo
  · calc
      _ ≤ _ := hi
      _ ≤ ((len : ℝ)*(1+η))*(a+a*η) :=
        mul_le_mul_of_nonneg_right (by linarith only [size]) (by positivity)
      _ = _ := by ring

end Erdos142Windows
