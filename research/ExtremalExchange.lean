import Mathlib.Combinatorics.Additive.AP.Three.Defs

open Finset

namespace Erdos142Extremal

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def IsMaximum (B A : Finset G) : Prop :=
  A ⊆ B ∧ ThreeAPFree (A : Set G) ∧ A.card = addRothNumber B

theorem reset {B R : Finset G} (hR : R ⊆ B) (hf : ThreeAPFree (R : Set G)) :
    ∃ A, IsMaximum B A ∧ R.card ≤ A.card := by
  obtain ⟨A, hB, hcard, hA⟩ := addRothNumber_spec B
  exact ⟨A, ⟨hB, hA, hcard⟩, hcard ▸ hf.le_addRothNumber hR⟩

/-- Local swaps can gain at most the deficit from the ambient maximum. -/
theorem exchange {B A R Y : Finset G} (hA : A ⊆ B) (hf : ThreeAPFree (A : Set G))
    (hR : R ⊆ A) (hY : Y ⊆ B \ A) (hs : ThreeAPFree ((A \ R ∪ Y : Finset G) : Set G)) :
    Y.card ≤ R.card + (addRothNumber B - A.card) := by
  have hsub : A \ R ∪ Y ⊆ B := Finset.union_subset
    (Finset.sdiff_subset.trans hA) (hY.trans Finset.sdiff_subset)
  have hd : Disjoint (A \ R) Y := Finset.disjoint_left.mpr fun _ hr hy =>
    (Finset.mem_sdiff.mp (hY hy)).2 (Finset.mem_sdiff.mp hr).1
  have hbound := hs.le_addRothNumber hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hR] at hbound
  have := hf.le_addRothNumber hA
  have := Finset.card_le_card hR
  omega

/-- After one deletion, any two individually admissible new sites have an old
midpoint or extrapolant. Odd-order groups have the required injective doubling. -/
theorem private_pair {B A : Finset G} (hm : IsMaximum B A)
    (hdouble : Function.Injective (fun x : G => x+x)) {a s t : G} (ha : a ∈ A)
    (hs : s ∈ B \ A) (ht : t ∈ B \ A) (hne : s ≠ t)
    (fs : ThreeAPFree (↑(insert s (A.erase a)) : Set G))
    (ft : ThreeAPFree (↑(insert t (A.erase a)) : Set G)) :
    ∃ v ∈ A.erase a, s+t = v+v ∨ s+v = t+t ∨ t+v = s+s := by
  let R := A.erase a
  let U := insert s (insert t R)
  have hsn := (Finset.mem_sdiff.mp hs).2
  have htn := (Finset.mem_sdiff.mp ht).2
  have sr : s ∉ R := fun h => hsn (Finset.mem_of_mem_erase h)
  have tr : t ∉ R := fun h => htn (Finset.mem_of_mem_erase h)
  have sub : U ⊆ B := Finset.insert_subset (Finset.mem_sdiff.mp hs).1
    (Finset.insert_subset (Finset.mem_sdiff.mp ht).1 (Finset.erase_subset _ _ |>.trans hm.1))
  have notFree : ¬ThreeAPFree (U : Set G) := by
    intro h
    have hc := h.le_addRothNumber sub
    rw [← hm.2.2, show U.card = R.card+1+1 by simp [U, Finset.card_insert_of_notMem, sr, tr, hne],
      show R.card = A.card-1 from Finset.card_erase_of_mem ha] at hc
    omega
  simp only [ThreeAPFree, not_forall] at notFree
  obtain ⟨x, hx, y, hy, z, hz, eq, hxy⟩ := notFree
  have hyz : y ≠ z := by rintro rfl; exact hxy (add_right_cancel eq)
  have hxz : x ≠ z := by rintro rfl; exact hxy (hdouble eq)
  have uses (s₀ t₀ : G) (f : ThreeAPFree (↑(insert t₀ R) : Set G))
      (hx' : x = s₀ ∨ x ∈ insert t₀ R) (hy' : y = s₀ ∨ y ∈ insert t₀ R)
      (hz' : z = s₀ ∨ z ∈ insert t₀ R) : x = s₀ ∨ y = s₀ ∨ z = s₀ := by
    by_contra! h
    exact hxy (f (hx'.resolve_left h.1) (hy'.resolve_left h.2.1) (hz'.resolve_left h.2.2) eq)
  have mem {v : G} (h : v ∈ U) : v = s ∨ v = t ∨ v ∈ R := by simpa [U] using h
  have onS := uses s t ft (Finset.mem_insert.mp hx) (Finset.mem_insert.mp hy) (Finset.mem_insert.mp hz)
  have rev {v : G} (h : v ∈ U) : v = t ∨ v ∈ insert s R := by
    simpa [Finset.mem_insert, or_left_comm] using mem h
  have onT := uses t s fs (rev hx) (rev hy) (rev hz)
  have mx := mem hx; have my := mem hy; have mz := mem hz
  change ∃ v ∈ R, s+t = v+v ∨ s+v = t+t ∨ t+v = s+s
  grind [add_comm]

end Erdos142Extremal
