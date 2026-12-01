import Erdos197Density.CutSequence
import Erdos197Density.CutModulusAverage
import Erdos197Density.SamplingLimits

namespace Erdos197Density

open Filter MeasureTheory Rows
open scoped Topology

private theorem integrableOn_bounded_envelope {f : ℝ → ℝ} (hmeas : Measurable f)
    {C : ℝ} (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ C) :
    IntegrableOn f (Set.Icc (0 : ℝ) 1) := by
  apply Integrable.of_bound hmeas.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [Real.norm_eq_abs] using hbound t ht

/-- A sequence of actual cut rows gives a finite chain for bounded almost-everywhere continuous envelopes. -/
theorem DyadicCutSequence.finiteProfileChain
    {single joint : ℝ → ℝ} {lowerBound : ℝ} {K q : ℕ}
    (cuts : DyadicCutSequence single joint lowerBound K q)
    (hsingleMeas : Measurable single) (hjointMeas : Measurable joint)
    (hsingleCont : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ContinuousAt single t)
    (hjointCont : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ContinuousAt joint t)
    (hsingleBound : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |single t| ≤ C)
    (hjointBound : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |joint t| ≤ C) :
    ∃ z : ℕ → ℝ → ℝ, FiniteProfileChain single joint lowerBound K z := by
  obtain ⟨Cs, hCs⟩ := hsingleBound
  obtain ⟨Cj, hCj⟩ := hjointBound
  obtain ⟨Ce, hCe⟩ := cuts.error_bounded
  have herr : ∀ i, ‖cuts.error i‖ ≤ Ce := fun i => by simpa only [Real.norm_eq_abs] using hCe i
  have hsingleInt := integrableOn_bounded_envelope hsingleMeas hCs
  have hjointInt := integrableOn_bounded_envelope hjointMeas hCj
  have hmodulus : ∀ m : ℕ, 0 < 2 ^ m * q := fun m => by have := cuts.modulus_pos; positivity
  apply exists_finiteProfileChain_of_cut_sequence single joint lowerBound K hsingleInt hjointInt
    cuts.length cuts.length_tendsto cuts.length_pos cuts.row q cuts.modulus_pos
    (fun m i t => single (samplePoint (cuts.length i) (2 ^ m * q) t) + cuts.error i)
    (fun m i t => joint (samplePoint (cuts.length i) (2 ^ m * q) t) / 2 + cuts.error i)
    ?_ ?_ cuts.single_bound cuts.joint_bound cuts.error cuts.error_tendsto cuts.fine_count
  · intro m _
    exact sampled_envelope_limit single hsingleMeas hsingleCont Cs
      (fun t ht => by simpa only [Real.norm_eq_abs] using hCs t ht)
      cuts.length cuts.length_tendsto cuts.length_pos (2 ^ m * q) (hmodulus m)
      cuts.error cuts.error_tendsto Ce herr
  · intro m _
    have hcont : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        ContinuousAt (fun t => joint t / 2) t := hjointCont.mono fun t ht => ht.div_const 2
    apply sampled_envelope_limit (fun t => joint t / 2) (hjointMeas.div_const 2)
      hcont (Cj / 2) ?_ cuts.length cuts.length_tendsto cuts.length_pos (2 ^ m * q) (hmodulus m)
      cuts.error cuts.error_tendsto Ce herr
    intro t ht
    simpa only [norm_div, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      div_le_div_of_nonneg_right (hCj t ht) (by norm_num : (0 : ℝ) ≤ 2)

/-- Modulus averaging for actual cuts and bounded piecewise-continuous valid row envelopes. -/
theorem hasAveragedProfile_of_cut_sequences
    (single joint : ℝ → ℝ) (lowerBound : ℝ) (q : ℕ)
    (hsingleMeas : Measurable single) (hjointMeas : Measurable joint)
    (hsingleCont : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ContinuousAt single t)
    (hjointCont : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ContinuousAt joint t)
    (hsingleBound : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |single t| ≤ C)
    (hjointBound : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |joint t| ≤ C)
    (hcuts : ∀ K : ℕ, Nonempty (DyadicCutSequence single joint lowerBound K q)) :
    HasAveragedProfile single joint lowerBound := by
  have hsingleInt := integrableOn_bounded_envelope hsingleMeas hsingleBound.choose_spec
  have hjointInt := integrableOn_bounded_envelope hjointMeas hjointBound.choose_spec
  apply hasAveragedProfile_of_finite_chains single joint lowerBound hsingleInt hjointInt
  intro K
  exact (Classical.choice (hcuts K)).finiteProfileChain hsingleMeas hjointMeas
    hsingleCont hjointCont hsingleBound hjointBound

end Erdos197Density
