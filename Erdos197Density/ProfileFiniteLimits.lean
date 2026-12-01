import Erdos197Density.ProfileLimits
import Erdos197Density.SimultaneousSupported

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

/-- Restrict convergence of profile tests on `[0,2]` to tests on `[0,1]`. -/
theorem profile_setIntegral_convergence_restrict
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hconv : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n => ∫ t in s, f n t ∂volume.restrict (Set.Icc (0 : ℝ) 2)) atTop
        (nhds (∫ t in s, g t ∂volume.restrict (Set.Icc (0 : ℝ) 2)))) :
    ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n => ∫ t in s, f n t ∂volume.restrict (Set.Icc (0 : ℝ) 1)) atTop
        (nhds (∫ t in s, g t ∂volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  intro s hs
  have hsub : s ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 2 :=
    Set.inter_subset_right.trans (Set.Icc_subset_Icc le_rfl (by norm_num))
  simpa only [Measure.restrict_restrict hs, Measure.restrict_restrict_of_subset hsub] using
    hconv (s ∩ Set.Icc (0 : ℝ) 1) (hs.inter measurableSet_Icc)

/-- Doubled tests also converge after restricting profile convergence to `[0,1]`. -/
theorem profile_setIntegral_convergence_double
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hconv : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n => ∫ t in s, f n t ∂volume.restrict (Set.Icc (0 : ℝ) 2)) atTop
        (nhds (∫ t in s, g t ∂volume.restrict (Set.Icc (0 : ℝ) 2)))) :
    ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n => ∫ t in s, f n (2 * t) ∂volume.restrict (Set.Icc (0 : ℝ) 1)) atTop
        (nhds (∫ t in s, g (2 * t) ∂volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hplain : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Icc (0 : ℝ) 2 →
      Tendsto (fun n => ∫ t in s, f n t) atTop (nhds (∫ t in s, g t)) := by
    intro s hs hsub
    simpa only [Measure.restrict_restrict_of_subset hsub] using hconv s hs
  intro s hs
  simpa only [Measure.restrict_restrict hs] using
    tendsto_setIntegral_double hplain (hs.inter measurableSet_Icc) Set.inter_subset_right

theorem integrableOn_unit_profile {f : ℝ → ℝ} (hmeas : Measurable f)
    (hunit : ∀ t, 0 ≤ f t ∧ f t ≤ 1) : IntegrableOn f (Set.Icc (0 : ℝ) 1) := by
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  exact Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit t).1] using (hunit t).2

theorem integrableOn_doubled_unit_profile {f : ℝ → ℝ} (hmeas : Measurable f)
    (hunit : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    IntegrableOn (fun t => f (2 * t)) (Set.Icc (0 : ℝ) 1) := by
  exact integrableOn_unit_profile (hmeas.comp (measurable_const.mul measurable_id))
    (fun t => hunit (2 * t))

end Erdos197Density

namespace Erdos197Density

open Filter MeasureTheory
open scoped Topology

theorem ProfileEnvelopeLimit.subsequence {limit : ℝ → ℝ} {upper : ℕ → ℝ → ℝ}
    (h : ProfileEnvelopeLimit limit upper) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ProfileEnvelopeLimit limit (fun n => upper (φ n)) := by
  obtain ⟨domination, hdom, hbound⟩ := h.dominated
  refine ⟨fun n => h.measurable (φ n), ⟨domination, hdom, fun n => hbound (φ n)⟩, ?_⟩
  filter_upwards [h.convergence] with t ht
  exact ht.comp hφ.tendsto_atTop

theorem ProfileEnvelopeLimit.ae_le_of_profile_convergence
    {limit g : ℝ → ℝ} {upper f : ℕ → ℝ → ℝ}
    (h : ProfileEnvelopeLimit limit upper)
    (hf : ∀ n, IntegrableOn (f n) (Set.Icc (0 : ℝ) 1))
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1))
    (hlimit : IntegrableOn limit (Set.Icc (0 : ℝ) 1))
    (hconv : ∀ s : Set ℝ, MeasurableSet s →
      Tendsto (fun n => ∫ t in s, f n t ∂volume.restrict (Set.Icc (0 : ℝ) 1)) atTop
        (nhds (∫ t in s, g t ∂volume.restrict (Set.Icc (0 : ℝ) 1))))
    (hbound : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), f n t ≤ upper n t) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), g t ≤ limit t := by
  obtain ⟨domination, hdom, hupperDom⟩ := h.dominated
  exact ae_le_of_setIntegral_convergence_with_envelopes hf hg hlimit
    (fun n => (h.measurable n).aestronglyMeasurable) hdom hupperDom h.convergence
    (fun s hs _ => hconv s hs) hbound

/-- Finite chains arise as simultaneous weak limits of actual bounded profile sequences. -/
theorem exists_finiteProfileChain_of_profile_sequences
    (single joint : ℝ → ℝ) (lowerBound : ℝ) (K : ℕ)
    (hsingleInt : IntegrableOn single (Set.Icc (0 : ℝ) 1))
    (hjointInt : IntegrableOn joint (Set.Icc (0 : ℝ) 1))
    (f : ℕ → ℕ → ℝ → ℝ) (hmeas : ∀ m n, Measurable (f m n))
    (hunit : ∀ m n t, 0 ≤ f m n t ∧ f m n t ≤ 1)
    (hsupport : ∀ m n t, t ∉ Set.Icc (0 : ℝ) 1 → f m n t = 0)
    (singleUpper jointUpper : ℕ → ℕ → ℝ → ℝ)
    (hsingleLim : ∀ m, m ≤ K → ProfileEnvelopeLimit single (singleUpper m))
    (hjointLim : ∀ m, m ≤ K → ProfileEnvelopeLimit (fun t => joint t / 2) (jointUpper m))
    (hsingle : ∀ m, m ≤ K → ∀ n,
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), f m n t ≤ singleUpper m n t)
    (hjoint : ∀ m, m ≤ K → ∀ n,
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        f m n t + 2 * f (m + 1) n (2 * t) ≤ jointUpper m n t)
    (error : ℕ → ℝ) (herror : Tendsto error atTop (nhds 0))
    (hmass : ∀ m, m ≤ K → ∀ n, lowerBound - error n ≤ profileMass (f m n)) :
    ∃ z : ℕ → ℝ → ℝ, FiniteProfileChain single joint lowerBound K z := by
  obtain ⟨g, hgmeas, hgunit, hgsupport, φ, hφ, hconv⟩ :=
    exists_simultaneous_supported_profile_subsequence f hmeas hunit hsupport
  have hfint : ∀ m n, IntegrableOn (f m n) (Set.Icc (0 : ℝ) 1) :=
    fun m n => integrableOn_unit_profile (hmeas m n) (hunit m n)
  have hgint : ∀ m, IntegrableOn (g m) (Set.Icc (0 : ℝ) 1) :=
    fun m => integrableOn_unit_profile (hgmeas m) (hgunit m)
  have hfdint : ∀ m n, IntegrableOn (fun t => f m n (2 * t)) (Set.Icc (0 : ℝ) 1) :=
    fun m n => integrableOn_doubled_unit_profile (hmeas m n) (hunit m n)
  have hgdint : ∀ m, IntegrableOn (fun t => g m (2 * t)) (Set.Icc (0 : ℝ) 1) :=
    fun m => integrableOn_doubled_unit_profile (hgmeas m) (hgunit m)
  have hconv01 := fun m => profile_setIntegral_convergence_restrict (hconv m)
  have hdouble01 := fun m => profile_setIntegral_convergence_double (hconv m)
  refine ⟨g, fun m _ => hgmeas m, fun m _ => hgunit m, fun m _ => hgsupport m, ?_, ?_, ?_⟩
  · intro m hm
    apply ((hsingleLim m hm).subsequence hφ).ae_le_of_profile_convergence
      (fun n => hfint m (φ n)) (hgint m) hsingleInt (hconv01 m)
    exact fun n => hsingle m hm (φ n)
  · intro m hm
    apply ((hjointLim m hm).subsequence hφ).ae_le_of_profile_convergence
      (fun n => (hfint m (φ n)).add ((hfdint (m + 1) (φ n)).const_mul 2))
      ((hgint m).add ((hgdint (m + 1)).const_mul 2)) (hjointInt.div_const 2) ?_
      (fun n => hjoint m hm (φ n))
    intro s hs
    simpa only [Pi.add_apply,
      integral_add (hfint m (φ _)).integrableOn ((hfdint (m + 1) (φ _)).const_mul 2).integrableOn,
      integral_add (hgint m).integrableOn ((hgdint (m + 1)).const_mul 2).integrableOn,
      integral_const_mul] using
      (hconv01 m s hs).add ((hdouble01 (m + 1) s hs).const_mul 2)
  · intro m hm
    have hmassconv : Tendsto (fun n => profileMass (f m (φ n))) atTop (nhds (profileMass (g m))) := by
      simpa only [profileMass, Measure.restrict_univ] using
        (hconv01 m Set.univ MeasurableSet.univ).const_mul 2
    have hleft : Tendsto (fun n => lowerBound - error (φ n)) atTop (nhds lowerBound) := by
      simpa only [Function.comp_def, sub_zero] using tendsto_const_nhds.sub (herror.comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hleft hmassconv (Eventually.of_forall fun n => hmass m hm (φ n))

end Erdos197Density
