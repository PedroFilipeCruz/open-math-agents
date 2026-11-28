import AcceptedPacking
import BlockDilation
import QuantitativeBridge

namespace Erdos142Assembly

open OAI.Erdos3

/-- `AcceptedPacking` is the unmodified accepted proof of R2.H2, not a proof of the parent. -/
theorem restricted_iff_reciprocal :
    OMA.R_Erdos142_erdos_142_variants_lower_R2.H1 ↔ ReciprocalProgressionTheorem := by
  have hw (A : Set ℕ) : reciprocalTerm A = Erdos142Dilation.weight A := by
    classical
    funext n
    by_cases hn : n ∈ A <;> simp [reciprocalTerm, Erdos142Dilation.weight, Set.indicator, hn]
  simpa only [OMA.R_Erdos142_erdos_142_variants_lower_R2.H1, ReciprocalProgressionTheorem,
    hw, HasAP, Erdos142Dilation.hasAP, Erdos142Dilation.blocks, Set.subset_def,
    Set.mem_ofPred_eq] using Erdos142Dilation.global_iff_on_blocks.symm

theorem lower_of_reciprocal (h : ReciprocalProgressionTheorem) :
    type_of% @Erdos142.erdos_142.variants.lower :=
  OMA.R_Erdos142_erdos_142_variants_lower_R2.main (restricted_iff_reciprocal.mpr h) OMA.solution

theorem lower_of_quantitative (h : QuantitativeDensityTheorem) :
    type_of% @Erdos142.erdos_142.variants.lower :=
  Erdos142Transfer.lower_of_quantitative h

end Erdos142Assembly
