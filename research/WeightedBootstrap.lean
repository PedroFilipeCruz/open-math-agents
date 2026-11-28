import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators ComplexConjugate

namespace Erdos142Weighted

/-- On modes missed by the cheap multiplier `m`, charge the error to the
energy detected by `n`, rather than the dimension of the entire spectrum. -/
theorem two_multiplier_error {ι : Type*} (S : Finset ι)
    (x a b c : ι → ℝ) (z m n : ι → ℂ) (k : ℕ) {ν τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hc : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 1)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ (x i)^k * ((a i)^2 * b i * c i))
    (hm : ∀ i ∈ S, ‖1-m i‖ ≤ 2)
    (cheap : ∀ i ∈ S, τ ≤ b i → ‖1-m i‖ ≤ ν)
    (full : ∀ i ∈ S, 1/2 ≤ x i → 1/2 ≤ ‖n i‖) :
    ‖∑ i ∈ S, z i * (1-m i)‖ ≤
      (ν + 2*(1/2 : ℝ)^k) * (∑ i ∈ S, (a i)^2*b i*c i) +
      8*τ * ∑ i ∈ S, (a i)^2*‖n i‖^2 := by
  let w (i : ι) := (a i)^2*b i*c i
  have point (i : ι) (hi : i ∈ S) :
      ‖z i * (1-m i)‖ ≤ (ν+2*(1/2 : ℝ)^k)*w i + 8*τ*((a i)^2*‖n i‖^2) := by
    have hw : 0 ≤ w i := mul_nonneg (mul_nonneg (sq_nonneg _) (hb i hi)) (hc i hi).1
    have hzk : ‖z i‖ ≤ w i := (hz i hi).trans <| by
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (hx i hi).1 (hx i hi).2 : (x i)^k ≤ 1) hw
    have hn0 : 0 ≤ 8*τ*((a i)^2*‖n i‖^2) := by positivity
    rw [norm_mul]
    by_cases hxi : x i < 1/2
    · have hsmall : ‖z i‖ ≤ (1/2 : ℝ)^k*w i :=
        (hz i hi).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx i hi).1 hxi.le k) hw)
      have h := mul_le_mul hsmall (hm i hi) (norm_nonneg _) (mul_nonneg (by positivity) hw)
      linarith only [h, mul_nonneg hν hw, hn0]
    · by_cases hbi : τ ≤ b i
      · have h := mul_le_mul hzk (cheap i hi hbi) (norm_nonneg _) hw
        have hpos : 0 ≤ 2*(1/2 : ℝ)^k*w i := by positivity
        linarith only [h, hpos, hn0]
      · have hbc : b i * c i ≤ τ :=
          (mul_le_of_le_one_right (hb i hi) (hc i hi).2).trans (le_of_not_ge hbi)
        have hzt : ‖z i‖ ≤ (a i)^2*τ := hzk.trans <| by
          simpa [w, mul_assoc] using mul_le_mul_of_nonneg_left hbc (sq_nonneg (a i))
        have h1 := mul_le_mul hzt (hm i hi) (norm_nonneg _) (mul_nonneg (sq_nonneg _) hτ)
        have h2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1/2) (norm_nonneg _)).2
          (full i hi (le_of_not_gt hxi))
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8*τ*(a i)^2 by positivity)
        have hpos : 0 ≤ (ν+2*(1/2 : ℝ)^k)*w i := by positivity
        linarith only [h1, h3, hpos]
  calc
    _ ≤ ∑ i ∈ S, ‖z i*(1-m i)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum point
    _ = _ := by simp only [w, Finset.sum_add_distrib, Finset.mul_sum]

theorem cheap_or_amplified {ι : Type*} (S : Finset ι)
    (x a b c : ι → ℝ) (z m n : ι → ℂ) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hc : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 1)
    (hz : ∀ i ∈ S, ‖z i‖ ≤ (x i)^22 * ((a i)^2*b i*c i))
    (hm : ∀ i ∈ S, ‖1-m i‖ ≤ 2)
    (cheap : ∀ i ∈ S, τ ≤ b i → ‖1-m i‖ ≤ 1/1048576)
    (full : ∀ i ∈ S, 1/2 ≤ x i → 1/2 ≤ ‖n i‖)
    (sift : (∑ i ∈ S, (a i)^2*b i*c i) ≤ 256*T) :
    ‖∑ i ∈ S, z i*(1-m i)‖ ≤ T/1024 ∨
      T ≤ 16384*τ * ∑ i ∈ S, (a i)^2*‖n i‖^2 := by
  have bound := two_multiplier_error S x a b c z m n 22 (by norm_num) hτ hx hb hc hz hm cheap full
  norm_num at bound
  by_contra! h
  linarith only [h.1, h.2, bound, sift, hT]

/-- The expensive price is charged only on steps whose log gain is at least half `log L`. -/
theorem rank_ledger {ι : Type*} (I : Finset ι) (r g : ι → ℝ) {C L : ℝ}
    (hC : 0 ≤ C) (hL : 2 ≤ L) (hg : ∀ i ∈ I, 0 ≤ g i) (budget : ∑ i ∈ I, g i ≤ L)
    (price : ∀ i ∈ I, r i ≤ C*L^3*g i ∨ (r i ≤ C*L^4 ∧ Real.log L ≤ 2*g i)) :
    (∑ i ∈ I, r i)*Real.log L ≤ 2*C*L^5 := by
  have hL0 : 0 ≤ L := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ L by linarith)
  have hlog' : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
  have per (i : ι) (hi : i ∈ I) : r i * Real.log L ≤ (2*C*L^4)*g i := by
    have hgi := hg i hi
    rcases price i hi with h | ⟨h, inc⟩
    · have h₁ := mul_le_mul_of_nonneg_right h hlog
      have h₂ := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ C*L^3*g i by positivity)
      have hp : 0 ≤ C*L^4*g i := by positivity
      linarith only [h₁, h₂, hp]
    · have h₁ := mul_le_mul_of_nonneg_right h hlog
      have h₂ := mul_le_mul_of_nonneg_left inc (show 0 ≤ C*L^4 by positivity)
      linarith only [h₁, h₂]
  calc
    _ = ∑ i ∈ I, r i*Real.log L := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum per
    _ = (2*C*L^4) * ∑ i ∈ I, g i := (Finset.mul_sum ..).symm
    _ ≤ (2*C*L^4)*L := mul_le_mul_of_nonneg_left budget (by positivity)
    _ = _ := by ring

theorem volume_ledger {r width C K L : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (rank : r*Real.log L ≤ C*L^5) (radius : width ≤ K*L*Real.log L) :
    r*width ≤ C*K*L^6 := by
  have h₁ := mul_le_mul_of_nonneg_left radius hr
  have h₂ := mul_le_mul_of_nonneg_right rank (mul_nonneg hK hL)
  linarith only [h₁,h₂]

/-- Reorient an almost-period estimate onto a capped mixed convolution.
The discarded term is a physical cross-tail, not a spectral dimension hypothesis. -/
theorem clipped_transfer {ι : Type*} (S : Finset ι) (w g newG : ι → ℝ)
    {H e δ start : ℝ} (hH : 0 < H) (hnew : ∀ i ∈ S, 0 ≤ newG i)
    (signal : start ≤ ∑ i ∈ S, w i*g i)
    (tail : (∑ i ∈ S, (w i - min (w i) H)*g i) ≤ e)
    (periods : |∑ i ∈ S, (min (w i) H / H)*(g i-newG i)| ≤ δ) :
    start-e-H*δ ≤ ∑ i ∈ S, w i*newG i := by
  have ap := mul_le_mul_of_nonneg_left (abs_le.mp periods).2 hH.le
  rw [Finset.mul_sum] at ap
  have cancel (i : ι) : H*(min (w i) H/H*(g i-newG i)) =
      min (w i) H*g i - min (w i) H*newG i := by field_simp
  simp only [cancel, Finset.sum_sub_distrib] at ap
  simp only [sub_mul, Finset.sum_sub_distrib] at tail
  have keep := Finset.sum_le_sum (s := S) fun i hi =>
    mul_le_mul_of_nonneg_right (min_le_left (w i) H) (hnew i hi)
  linarith only [signal,tail,ap,keep]

section Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def synth (a : AddChar G ℂ → ℂ) (y : G) : ℂ := ∑ χ, a χ * χ y

noncomputable def coeff (f : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  ((AddChar.complexBasis G).repr (fun y => (f y : ℂ))) χ

noncomputable def multiplier (q : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  ∑ t, (q t : ℂ)*χ t

noncomputable def smooth (q f : G → ℝ) (y : G) : ℝ := ∑ t, q t*f (y+t)

private theorem reconstruct (f : G → ℝ) (y : G) : synth (coeff f) y = (f y : ℂ) := by
  have h := congrFun ((AddChar.complexBasis G).sum_repr (fun t => (f t : ℂ))) y
  simpa only [synth, coeff, Fintype.sum_apply, Pi.smul_apply, AddChar.complexBasis_apply,
    smul_eq_mul] using h

private theorem orth (χ ψ : AddChar G ℂ) :
    (𝔼 t, χ t * conj (ψ t)) = if ψ = χ then 1 else 0 := by
  simpa only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply] using
    AddChar.wInner_cWeight_eq_boole ψ χ

theorem coeff_eq_expect (f : G → ℝ) (ψ : AddChar G ℂ) :
    coeff f ψ = 𝔼 y, (f y : ℂ)*conj (ψ y) := by
  classical
  symm
  simp_rw [← reconstruct f]
  simp only [synth, Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect]
  simp [orth]

theorem multiplier_close (q : G → ℝ) (hq : ∀ t, 0 ≤ q t) (h₁ : ∑ t, q t = 1)
    (χ : AddChar G ℂ) {η : ℝ} (h : ∀ t, 0 < q t → ‖1 - χ t‖ ≤ η) :
    ‖1 - multiplier q χ‖ ≤ η := by
  have he : 1 - multiplier q χ = ∑ t, (q t : ℂ)*(1-χ t) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Complex.ofReal_sum, h₁,
      Complex.ofReal_one, multiplier]
  rw [he]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ t, q t*η := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq t)]
      rcases (hq t).eq_or_lt with h₀ | hp
      · simp [← h₀]
      · exact mul_le_mul_of_nonneg_left (h t hp) (hq t)
    _ = _ := by rw [← Finset.sum_mul, h₁, one_mul]

theorem parseval_synth (a : AddChar G ℂ → ℂ) :
    (𝔼 y, ‖synth a y‖^2) = ∑ χ, ‖a χ‖^2 := by
  classical
  have pair (χ ψ : AddChar G ℂ) :
      (𝔼 y, (a χ * χ y) * conj (a ψ * ψ y)) =
        if ψ = χ then ((‖a χ‖^2 : ℝ) : ℂ) else 0 := by
    calc
      _ = (a χ * conj (a ψ)) * (𝔼 y, χ y * conj (ψ y)) := by
        rw [Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro i _; rw [map_mul]; ring
      _ = _ := by rw [orth]; split_ifs with h <;> simp [h, Complex.mul_conj, Complex.sq_norm]
  have he : (𝔼 y, synth a y * conj (synth a y)) = ∑ χ, ((‖a χ‖^2 : ℝ) : ℂ) := by
    simp only [synth, map_sum, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm, pair]
    simp
  apply Complex.ofReal_injective
  simpa only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.mul_conj, Complex.normSq_eq_norm_sq] using he

private theorem action (q : G → ℝ) (a : AddChar G ℂ → ℂ) (y : G) :
    synth (fun χ => a χ * multiplier q χ) y = ∑ t, (q t : ℂ)*synth a (y+t) := by
  calc
    _ = ∑ χ : AddChar G ℂ, ∑ t, (q t : ℂ)*(a χ * χ (y+t)) := by
      simp only [synth, multiplier, Finset.mul_sum, Finset.sum_mul, AddChar.map_add_eq_mul]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro t _; ring
    _ = _ := by rw [Finset.sum_comm]; simp only [synth, Finset.mul_sum]

private theorem smooth_synth (q f : G → ℝ) (y : G) :
    synth (fun χ => coeff f χ * multiplier q χ) y = (smooth q f y : ℂ) := by
  simp only [action, reconstruct, smooth, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem avg_le_peak (q g : G → ℝ) (hq : ∀ t, 0 ≤ q t) (h₁ : ∑ t, q t = 1) :
    ∃ y, smooth q g 0 ≤ g y := by
  obtain ⟨y, _, hmax⟩ := Finset.exists_max_image (univ : Finset G) g univ_nonempty
  refine ⟨y, ?_⟩
  calc
    _ ≤ ∑ t, q t*g y := Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (hmax _ (mem_univ _)) (hq t)
    _ = _ := by rw [← Finset.sum_mul, h₁, one_mul]

/-- Energy surviving an averaging kernel is a lower bound for an actual translated density. -/
theorem energy_has_peak (q f : G → ℝ) (hq : ∀ t, 0 ≤ q t) (hq₁ : ∑ t, q t = 1)
    (hf : ∀ y, 0 ≤ f y) (hf₁ : ∑ y, f y = Fintype.card G) :
    ∃ y, (∑ χ, ‖coeff f χ‖^2 * ‖multiplier q χ‖^2) ≤ smooth q f y := by
  let g := smooth q f
  have gpos (y : G) : 0 ≤ g y := Finset.sum_nonneg fun t _ => mul_nonneg (hq t) (hf _)
  have mass : ∑ y, g y = Fintype.card G := by
    change (∑ y, ∑ t, q t*f (y+t)) = _
    rw [Finset.sum_comm]
    have tr (t : G) : ∑ y, f (y+t) = ∑ y, f y := Equiv.sum_comp (Equiv.addRight t) f
    simp only [← Finset.mul_sum, tr, hf₁, ← Finset.sum_mul, hq₁, one_mul]
  have pars := parseval_synth (fun χ => coeff f χ * multiplier q χ)
  simp only [smooth_synth, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, mul_pow] at pars
  obtain ⟨y, _, hmax⟩ := Finset.exists_max_image (univ : Finset G) g univ_nonempty
  refine ⟨y, ?_⟩
  rw [← pars, Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ t, g t*g y := Finset.sum_le_sum fun t _ => by
      simpa only [sq] using mul_le_mul_of_nonneg_left (hmax t (mem_univ t)) (gpos t)
    _ = _ := by rw [← Finset.sum_mul, mass, mul_comm]

/-- Physical-space bootstrap. `q` is the remaining probability kernel in the
smoothed signal; `u` and `v` are the cheap and full-spectrum Bohr averages. -/
theorem physical_alternative (f q u v : G → ℝ) (x b c : AddChar G ℂ → ℝ)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (hf : ∀ t, 0 ≤ f t) (hf₁ : ∑ t, f t = Fintype.card G)
    (hq : ∀ t, 0 ≤ q t) (hq₁ : ∑ t, q t = 1)
    (hv : ∀ t, 0 ≤ v t) (hv₁ : ∑ t, v t = 1)
    (hx : ∀ χ, 0 ≤ x χ ∧ x χ ≤ 1) (hb : ∀ χ, 0 ≤ b χ) (hc : ∀ χ, 0 ≤ c χ ∧ c χ ≤ 1)
    (hz : ∀ χ, ‖coeff f χ * multiplier q χ‖ ≤ (x χ)^22 * (‖coeff f χ‖^2*b χ*c χ))
    (hu : ∀ χ, ‖1-multiplier u χ‖ ≤ 2)
    (cheap : ∀ χ, τ ≤ b χ → ‖1-multiplier u χ‖ ≤ 1/1048576)
    (full : ∀ χ, 1/2 ≤ x χ → 1/2 ≤ ‖multiplier v χ‖)
    (sift : (∑ χ, ‖coeff f χ‖^2*b χ*c χ) ≤ 256*T)
    (signal : (1-1/512)*T ≤ smooth q f 0) :
    (∃ y, (1-1/256)*T ≤ smooth u f y) ∨ (∃ y, T ≤ 16384*τ*smooth v f y) := by
  let z (χ : AddChar G ℂ) := coeff f χ * multiplier q χ
  rcases cheap_or_amplified univ x (fun χ => ‖coeff f χ‖) b c z (multiplier u)
    (multiplier v) hT hτ (fun i _ => hx i) (fun i _ => hb i) (fun i _ => hc i)
    (fun i _ => hz i) (fun i _ => hu i) (fun i _ => cheap i) (fun i _ => full i) sift with h | h
  · left
    have diff : (∑ χ, z χ*(1-multiplier u χ)) =
        ((smooth q f 0 - smooth q (smooth u f) 0 : ℝ) : ℂ) := by
      have h₂ := action q (fun χ => coeff f χ * multiplier u χ) 0
      simp only [smooth_synth, ← Complex.ofReal_mul, ← Complex.ofReal_sum] at h₂
      change _ = ((smooth q (smooth u f) 0 : ℝ) : ℂ) at h₂
      rw [Complex.ofReal_sub, ← smooth_synth q f, ← h₂]
      simp only [synth, AddChar.map_zero_eq_one, mul_one, ← Finset.sum_sub_distrib, z]
      apply Finset.sum_congr rfl; intro χ _; ring
    rw [diff, Complex.norm_real, Real.norm_eq_abs] at h
    obtain ⟨y, hy⟩ := avg_le_peak q (smooth u f) hq hq₁
    exact ⟨y, by linarith only [(abs_le.mp h).2, signal, hy, hT]⟩
  · obtain ⟨y, hy⟩ := energy_has_peak v f hv hv₁ hf hf₁
    exact Or.inr ⟨y, h.trans (mul_le_mul_of_nonneg_left hy (by positivity))⟩

/-- Controlling the union of the two sifted spectra on the same cheap Bohr
set improves the expensive gain from order `1/τ` to order `1/τ²`. -/
theorem two_sifted_spectra (f q u v : G → ℝ) (x b c : AddChar G ℂ → ℝ)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (hf : ∀ t, 0 ≤ f t) (hf₁ : ∑ t, f t = Fintype.card G)
    (hq : ∀ t, 0 ≤ q t) (hq₁ : ∑ t, q t = 1)
    (hu : ∀ t, 0 ≤ u t) (hu₁ : ∑ t, u t = 1)
    (hv : ∀ t, 0 ≤ v t) (hv₁ : ∑ t, v t = 1)
    (hx : ∀ χ, 0 ≤ x χ ∧ x χ ≤ 1) (hb : ∀ χ, 0 ≤ b χ) (hc : ∀ χ, 0 ≤ c χ)
    (hz : ∀ χ, ‖coeff f χ * multiplier q χ‖ ≤ (x χ)^22 * (‖coeff f χ‖^2*b χ*c χ))
    (cheap : ∀ χ, τ ≤ b χ ∨ τ ≤ c χ → ∀ t, 0 < u t → ‖1-χ t‖ ≤ 1/1048576)
    (full : ∀ χ, 1/2 ≤ x χ → ∀ t, 0 < v t → ‖1-χ t‖ ≤ 1/2)
    (sift : (∑ χ, ‖coeff f χ‖^2*b χ*c χ) ≤ 256*T)
    (signal : (1-1/512)*T ≤ smooth q f 0) :
    (∃ y, (1-1/256)*T ≤ smooth u f y) ∨ (∃ y, T ≤ 16384*τ^2*smooth v f y) := by
  apply physical_alternative f q u v x (fun χ => b χ*c χ) (fun _ => 1)
    hT (sq_nonneg τ) hf hf₁ hq hq₁ hv hv₁ hx (fun χ => mul_nonneg (hb χ) (hc χ))
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by simpa [mul_assoc] using hz) ?_ ?_ ?_
    (by simpa [mul_assoc] using sift) signal
  · intro χ
    apply multiplier_close u hu hu₁
    intro t _
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖χ t‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, χ.norm_apply]; norm_num
  · intro χ ht
    apply multiplier_close u hu hu₁ χ (cheap χ ?_)
    by_contra! h
    have bad : b χ*c χ < τ*τ :=
      (mul_le_mul_of_nonneg_right h.1.le (hc χ)).trans_lt (mul_lt_mul_of_pos_left h.2 hτ)
    linarith only [ht,bad]
  · intro χ ht
    have near := multiplier_close v hv hv₁ χ (full χ ht)
    have tri := norm_sub_le (1-multiplier v χ) (-(multiplier v χ))
    rw [sub_neg_eq_add, sub_add_cancel, norm_one, norm_neg] at tri
    linarith only [tri,near]

end Fourier

end Erdos142Weighted
