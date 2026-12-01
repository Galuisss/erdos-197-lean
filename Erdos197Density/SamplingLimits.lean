import Erdos197Density.Sampling
import Erdos197Density.ProfileFiniteLimits

namespace Erdos197Density.Rows

open Filter MeasureTheory
open scoped Topology

theorem samplePoint_measurable (n q : ℕ) : Measurable (samplePoint n q) := by
  have hmap : Measurable (fun gap : ℕ => ((q * gap : ℕ) : ℝ) / n) := measurable_of_countable _
  exact hmap.comp ((measurable_const.mul measurable_id).div_const (q : ℝ)).nat_floor

/-- Bounded envelopes continuous almost everywhere remain valid under vanishing sampling meshes. -/
theorem sampled_envelope_limit
    (envelope : ℝ → ℝ) (hmeas : Measurable envelope)
    (hcontinuous : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ContinuousAt envelope t)
    (C : ℝ) (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖envelope t‖ ≤ C)
    (length : ℕ → ℕ) (hlength : Tendsto length atTop atTop) (hlengthPos : ∀ i, 0 < length i)
    (q : ℕ) (hq : 0 < q) (error : ℕ → ℝ) (herror : Tendsto error atTop (nhds 0))
    (E : ℝ) (herrorBound : ∀ i, ‖error i‖ ≤ E) :
    ProfileEnvelopeLimit envelope (fun i t => envelope (samplePoint (length i) q t) + error i) := by
  refine ⟨fun i => (hmeas.comp (samplePoint_measurable _ _)).add measurable_const,
    ⟨fun _ => C + E, integrable_const _, ?_⟩, ?_⟩
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hp := samplePoint_bounds (length i) q (hlengthPos i) hq ht.1
    have hpt : samplePoint (length i) q t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hp.1, hp.2.1.trans ht.2⟩
    exact (norm_add_le _ _).trans (add_le_add (hbound _ hpt) (herrorBound i))
  · filter_upwards [hcontinuous, ae_restrict_mem measurableSet_Icc] with t ht htin
    simpa only [Function.comp_def, add_zero] using
      (ht.tendsto.comp (tendsto_samplePoint hlength hlengthPos q hq htin.1)).add herror

end Erdos197Density.Rows
