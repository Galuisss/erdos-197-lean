import Erdos197Density.SingleCertificateBounds
import Erdos197Density.NumericInterfaces
import Erdos197Density.SamplingLimits

/-! Uniform sampled-row bounds from a finite single-difference affine cover. -/

namespace Erdos197Density

open Filter MeasureTheory Rows Certificates
open scoped Topology

def SingleLineSound (budget : ℝ) (line : AffineBound) : Prop :=
  ∀ M, 0 < M → ∀ w : Row M, RealizableRow M (extend w) →
    ∀ δ : ℝ, 0 ≤ δ → holeFraction w ≤ budget + δ →
      ∀ gap, 0 < gap → gap ≤ M → 960 ∣ gap →
        (gap : ℝ) / M ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ) →
          (expectedDiscordance w gap : ℝ) / M ≤
            line.value ((gap : ℝ) / M) + 256 * δ

noncomputable def clippedAffine (line : AffineBound) (t : ℝ) : ℝ :=
  max 0 (min 1 (line.value t))

noncomputable def domainEnvelope (line : AffineBound) (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ) then clippedAffine line t else 1

noncomputable def affineCoverEnvelope : List AffineBound → ℝ → ℝ
  | [], _ => 1
  | line :: rest, t => min (domainEnvelope line t) (affineCoverEnvelope rest t)

theorem clippedAffine_unit (line : AffineBound) (t : ℝ) :
    0 ≤ clippedAffine line t ∧ clippedAffine line t ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem domainEnvelope_unit (line : AffineBound) (t : ℝ) :
    0 ≤ domainEnvelope line t ∧ domainEnvelope line t ≤ 1 := by
  unfold domainEnvelope
  split_ifs
  · exact clippedAffine_unit line t
  · norm_num

theorem affineCoverEnvelope_unit (lines : List AffineBound) (t : ℝ) :
    0 ≤ affineCoverEnvelope lines t ∧ affineCoverEnvelope lines t ≤ 1 := by
  induction lines with
  | nil => norm_num [affineCoverEnvelope]
  | cons line rest ih =>
    exact ⟨le_min (domainEnvelope_unit line t).1 ih.1,
      (min_le_left _ _).trans (domainEnvelope_unit line t).2⟩

theorem clippedAffine_measurable (line : AffineBound) : Measurable (clippedAffine line) := by
  unfold clippedAffine AffineBound.value
  fun_prop

theorem domainEnvelope_measurable (line : AffineBound) : Measurable (domainEnvelope line) := by
  exact (clippedAffine_measurable line).piecewise measurableSet_Icc measurable_const

theorem affineCoverEnvelope_measurable (lines : List AffineBound) :
    Measurable (affineCoverEnvelope lines) := by
  induction lines with
  | nil => exact measurable_const
  | cons line rest ih => exact (domainEnvelope_measurable line).min ih

theorem domainEnvelope_continuousAt (line : AffineBound) {t : ℝ}
    (hlo : t ≠ (line.lower : ℝ)) (hhi : t ≠ (line.upper : ℝ)) :
    ContinuousAt (domainEnvelope line) t := by
  have hc : Continuous (clippedAffine line) := by
    unfold clippedAffine AffineBound.value
    fun_prop
  by_cases ht : t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ)
  · have hlt : (line.lower : ℝ) < t := lt_of_le_of_ne ht.1 (Ne.symm hlo)
    have hgt : t < (line.upper : ℝ) := lt_of_le_of_ne ht.2 hhi
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hlt hgt] with x hx
    exact ite_eq_left ⟨hx.1.le, hx.2.le⟩
  · have hout : t < (line.lower : ℝ) ∨ (line.upper : ℝ) < t := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      exact ht
    apply continuousAt_const.congr_of_eventuallyEq
    rcases hout with hleft | hright
    · filter_upwards [Iio_mem_nhds hleft] with x hx
      exact ite_eq_right (fun h => (not_le_of_gt hx) h.1)
    · filter_upwards [Ioi_mem_nhds hright] with x hx
      exact ite_eq_right (fun h => (not_le_of_gt hx) h.2)

theorem domainEnvelope_ae_continuous (line : AffineBound) :
    ∀ᵐ t ∂volume, ContinuousAt (domainEnvelope line) t := by
  have hlo : ∀ᵐ t ∂volume, t ≠ (line.lower : ℝ) := by simp [ae_iff]
  have hhi : ∀ᵐ t ∂volume, t ≠ (line.upper : ℝ) := by simp [ae_iff]
  filter_upwards [hlo, hhi] with t ht ht'
  exact domainEnvelope_continuousAt line ht ht'

theorem affineCoverEnvelope_ae_continuous (lines : List AffineBound) :
    ∀ᵐ t ∂volume, ContinuousAt (affineCoverEnvelope lines) t := by
  induction lines with
  | nil => exact Eventually.of_forall fun _ => continuousAt_const
  | cons line rest ih =>
    filter_upwards [domainEnvelope_ae_continuous line, ih] with t ht ht'
    exact ht.min ht'

theorem affineCoverEnvelope_le {lines : List AffineBound} {line : AffineBound}
    (hline : line ∈ lines) (ha : SingleLineArithmetic line) {t : ℝ}
    (ht : t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ)) :
    affineCoverEnvelope lines t ≤ line.value t := by
  have hclip : clippedAffine line t ≤ line.value t :=
    max_le (singleLineArithmetic_nonneg ha ht) (min_le_right _ _)
  induction lines with
  | nil => simp at hline
  | cons first rest ih =>
    rcases List.mem_cons.mp hline with rfl | hm
    · exact (min_le_left _ _).trans (by simpa [domainEnvelope, ht] using hclip)
    · exact (min_le_right _ _).trans (ih hm)

theorem affineCoverEnvelope_integral_bound {certificate : Certificate}
    (hc : SingleArithmeticValid certificate) :
    2 * (∫ t in Set.Icc (0 : ℝ) 1, affineCoverEnvelope certificate.lines.toList t) ≤
      (certificate.bound : ℝ) := by
  let f := (Set.Icc (0 : ℝ) 1).indicator (affineCoverEnvelope certificate.lines.toList)
  have hf : CertificateProfileBounds certificate f := by
    refine ⟨(affineCoverEnvelope_measurable _).indicator measurableSet_Icc, ?_, ?_, ?_, ?_⟩
    · intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · simpa [f, Set.indicator_of_mem ht] using (affineCoverEnvelope_unit certificate.lines.toList t).1
      · simp [f, ht]
    · intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · simpa [f, Set.indicator_of_mem ht] using (affineCoverEnvelope_unit certificate.lines.toList t).2
      · simp [f, ht]
    · intro t ht
      exact Set.indicator_of_notMem ht _
    · intro line hline
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [(hc.lines line hline).1]
      simp only [Bool.false_eq_true, ite_false]
      by_cases hunit : t ∈ Set.Icc (0 : ℝ) 1
      · simpa [f, Set.indicator_of_mem hunit] using
          affineCoverEnvelope_le hline (hc.lines line hline) ht
      · simpa [f, hunit] using singleLineArithmetic_nonneg (hc.lines line hline) ht
  simpa only [profileMass, f, setIntegral_indicator measurableSet_Icc, Set.inter_self] using
    single_certificate_profileMass_le_bound hc hf

theorem sampledProfile_le_affineCoverEnvelope_of_dvd {certificate : Certificate} {budget δ : ℝ}
    {q : ℕ} (hq : 0 < q) (hdiv : 960 ∣ q)
    (hprices : ∀ line ∈ certificate.lines.toList, SingleLineSound budget line)
    (hδ : 0 ≤ δ) {M : ℕ} (hM : 0 < M) (w : Row M)
    (hw : RealizableRow M (extend w)) (hholes : holeFraction w ≤ budget + δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sampledProfile w q t ≤
      affineCoverEnvelope certificate.lines.toList (samplePoint M q t) + 256 * δ := by
  let gap := q * ⌊(M : ℝ) * t / q⌋₊
  have hp := samplePoint_bounds M q hM hq ht.1
  have hgapM : gap ≤ M := by
    have hreal : (gap : ℝ) / M ≤ 1 := hp.2.1.trans ht.2
    have hpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hh := (div_le_iff₀ hpos).mp hreal
    have hh' : (gap : ℝ) ≤ M := by simpa only [one_mul] using hh
    exact_mod_cast hh'
  have hscore := sampledProfile_unit w q t
  have herr : 0 ≤ 256 * δ := by positivity
  have hlocal : ∀ line ∈ certificate.lines.toList,
      sampledProfile w q t ≤ domainEnvelope line (samplePoint M q t) + 256 * δ := by
    intro line hline
    by_cases hdom : samplePoint M q t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ)
    · rw [domainEnvelope, ite_eq_left hdom]
      by_cases hg : 0 < gap
      · have hh := hprices line hline M hM w hw δ hδ hholes gap hg hgapM
          (dvd_trans hdiv (dvd_mul_right q _)) hdom
        change sampledProfile w q t ≤ line.value (samplePoint M q t) + 256 * δ at hh
        have hmin : sampledProfile w q t - 256 * δ ≤ min 1 (line.value (samplePoint M q t)) :=
          le_min (by linarith [hscore.2]) (by linarith)
        have hmax := le_max_right 0 (min 1 (line.value (samplePoint M q t)))
        unfold clippedAffine
        linarith
      · have hz : gap = 0 := by omega
        have hs : sampledProfile w q t = 0 := by
          change (expectedDiscordance w gap : ℝ) / M = 0
          simp [hz]
        rw [hs]
        exact add_nonneg (clippedAffine_unit _ _).1 herr
    · rw [domainEnvelope, ite_eq_right hdom]
      linarith [hscore.2]
  have hfold : ∀ lines : List AffineBound,
      (∀ line ∈ lines, sampledProfile w q t ≤ domainEnvelope line (samplePoint M q t) + 256 * δ) →
        sampledProfile w q t ≤ affineCoverEnvelope lines (samplePoint M q t) + 256 * δ := by
    intro lines
    induction lines with
    | nil => intro _; simpa only [affineCoverEnvelope] using (by linarith [hscore.2] : sampledProfile w q t ≤ 1 + 256 * δ)
    | cons line rest ih =>
      intro hh
      have hhead := hh line (by simp)
      have htail := ih (fun l hl => hh l (by simp [hl]))
      have hmin := le_min (by linarith : sampledProfile w q t - 256 * δ ≤ domainEnvelope line (samplePoint M q t))
        (by linarith : sampledProfile w q t - 256 * δ ≤ affineCoverEnvelope rest (samplePoint M q t))
      change sampledProfile w q t ≤ min _ _ + 256 * δ
      linarith
  exact hfold _ hlocal

theorem sampledProfile_le_affineCoverEnvelope {certificate : Certificate} {budget δ : ℝ}
    (hprices : ∀ line ∈ certificate.lines.toList, SingleLineSound budget line)
    (hδ : 0 ≤ δ) {M : ℕ} (hM : 0 < M) (w : Row M)
    (hw : RealizableRow M (extend w)) (hholes : holeFraction w ≤ budget + δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sampledProfile w 960 t ≤
      affineCoverEnvelope certificate.lines.toList (samplePoint M 960 t) + 256 * δ :=
  sampledProfile_le_affineCoverEnvelope_of_dvd (by decide) (dvd_refl 960)
    hprices hδ hM w hw hholes ht

theorem affineCoverEnvelope_sample_integral_tendsto (lines : List AffineBound)
    (q : ℕ) (hq : 0 < q) :
    Tendsto (fun n : ℕ => ∫ t in Set.Icc (0 : ℝ) 1,
      affineCoverEnvelope lines (samplePoint (n + 1) q t)) atTop
        (nhds (∫ t in Set.Icc (0 : ℝ) 1, affineCoverEnvelope lines t)) := by
  have hlength : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    exact eventually_atTop.2 ⟨N, fun n hn => by omega⟩
  have henv := sampled_envelope_limit (affineCoverEnvelope lines)
    (affineCoverEnvelope_measurable lines)
    (ae_restrict_of_ae (affineCoverEnvelope_ae_continuous lines))
    1 (fun t _ => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (affineCoverEnvelope_unit lines t).1] using
        (affineCoverEnvelope_unit lines t).2)
    (fun n : ℕ => n + 1) hlength (fun n => by omega) q hq
    (fun _ => 0) tendsto_const_nhds 0 (fun _ => by simp)
  obtain ⟨domination, hdom, hbound⟩ := henv.dominated
  simpa only [add_zero] using
    tendsto_integral_of_dominated_convergence domination
      (fun n => (henv.measurable n).aestronglyMeasurable) hdom hbound henv.convergence

theorem singleDifferenceBound_of_certificate {certificate : Certificate} {budget upper : ℝ}
    (hc : SingleArithmeticValid certificate) (hupper : (certificate.bound : ℝ) ≤ upper)
    (hprices : ∀ line ∈ certificate.lines.toList, SingleLineSound budget line) :
    SingleDifferenceBound budget upper := by
  intro ε hε
  have hδ : 0 < ε / 1024 := by positivity
  refine ⟨ε / 1024, hδ, ?_⟩
  let envelope := affineCoverEnvelope certificate.lines.toList
  have hintegral := affineCoverEnvelope_sample_integral_tendsto certificate.lines.toList 960 (by decide)
  have hI : ∀ᶠ n : ℕ in atTop,
      (∫ t in Set.Icc (0 : ℝ) 1, envelope (samplePoint (n + 1) 960 t)) ≤
        (∫ t in Set.Icc (0 : ℝ) 1, envelope t) + ε / 8 :=
    (hintegral.eventually_lt_const (by linarith)).mono fun _ h => h.le
  have hlength : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    exact eventually_atTop.2 ⟨N, fun n hn => by omega⟩
  have hmesh := ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
    hlength).const_div_atTop (1920 : ℝ)
  have hsmall : ∀ᶠ n : ℕ in atTop, (1920 : ℝ) / (n + 1 : ℕ) ≤ ε / 4 :=
    (hmesh.eventually_lt_const (by linarith)).mono fun _ h => h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hI.and hsmall)
  refine ⟨N + 1, ?_⟩
  intro M hM w hw hholes
  have hMpos : 0 < M := by omega
  have hpred : M - 1 + 1 = M := by omega
  obtain ⟨hEI, hmeshM⟩ := hN (M - 1) (by omega)
  rw [hpred] at hEI hmeshM
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    sampledProfile_le_affineCoverEnvelope hprices hδ.le hMpos w hw hholes ht
  have hleftInt := integrableOn_unit_profile (sampledProfile_measurable w 960)
    (sampledProfile_unit w 960)
  have hrightInt := integrableOn_unit_profile
    ((affineCoverEnvelope_measurable certificate.lines.toList).comp (samplePoint_measurable M 960))
    (fun t => affineCoverEnvelope_unit certificate.lines.toList (samplePoint M 960 t))
  have hmono := integral_mono_ae hleftInt (hrightInt.add (integrable_const (256 * (ε / 1024))))
    (show ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      sampledProfile w 960 t ≤ envelope (samplePoint M 960 t) + 256 * (ε / 1024) from by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hpoint t ht)
  change (∫ t in Set.Icc (0 : ℝ) 1, sampledProfile w 960 t) ≤
    ∫ t in Set.Icc (0 : ℝ) 1, envelope (samplePoint M 960 t) + 256 * (ε / 1024) at hmono
  rw [integral_add (f := fun t : ℝ => envelope (samplePoint M 960 t))
    (g := fun _ : ℝ => 256 * (ε / 1024)) hrightInt (integrable_const (256 * (ε / 1024)))] at hmono
  have hmono' : (∫ t in Set.Icc (0 : ℝ) 1, sampledProfile w 960 t) ≤
      (∫ t in Set.Icc (0 : ℝ) 1, envelope (samplePoint M 960 t)) + 256 * (ε / 1024) := by
    simpa using hmono
  have hmass := affineCoverEnvelope_integral_bound hc
  have herror := (abs_le.mp (sampledProfile_integral_error w hMpos 960 (by decide))).1
  norm_num only [Nat.cast_ofNat] at herror
  have hmeshM' : (960 : ℝ) / M ≤ ε / 8 := by
    have heq : (1920 : ℝ) / M = 2 * ((960 : ℝ) / M) := by ring
    rw [heq] at hmeshM
    linarith
  change 2 * (∫ t in Set.Icc (0 : ℝ) 1, envelope t) ≤ (certificate.bound : ℝ) at hmass
  linarith only [hmono', hmass, hupper, hEI, hmeshM', herror]

end Erdos197Density
