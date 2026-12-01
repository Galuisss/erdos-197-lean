import Erdos197Density.SingleOracle
import Erdos197Density.CutAverage
import Erdos197Density.CertificateBounds
import Erdos197Density.JointLineArithmetic
import Erdos197Density.SourcePrices

/-! Actual affine row bounds imply the two joint difference estimates. -/

namespace Erdos197Density

open Filter MeasureTheory Rows Certificates
open scoped Topology
noncomputable section
open Classical

def JointLineSound (budget : ℝ) (line : AffineBound) : Prop :=
  ∀ M, 0 < M → ∀ w : Row M, RealizableRow M (extend w) →
    ∀ δ : ℝ, 0 ≤ δ → holeFraction w ≤ budget + δ →
      ∀ gap, 0 < gap → gap ≤ M → 960 ∣ gap →
        (gap : ℝ) / M ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ) →
          2 * ((expectedDiscordance w gap : ℝ) + 2 * (expectedDiscordance w (2 * gap) : ℝ)) / M ≤
            line.value ((gap : ℝ) / M) + 256 * δ

theorem Certificates.SourceDomainValid.domain_unit {line : AffineBound} (h : SourceDomainValid line) :
    0 ≤ (line.lower : ℝ) ∧ (line.upper : ℝ) ≤ 1 := by
  have hrat : (0 : ℚ) ≤ line.lower ∧ line.upper ≤ 1 := by
    cases hs : line.source with
    | singleTrivial =>
      simp only [SourceDomainValid, hs] at h
      rcases h with ⟨_, _, hl, hu⟩
      rw [hl, hu]
      norm_num
    | jointTrivial half =>
      cases half <;> simp [SourceDomainValid, hs] at h <;>
        rcases h with ⟨_, _, hl, hu⟩ <;> rw [hl, hu] <;> norm_num
    | singleRow q n price =>
      simp only [SourceDomainValid, hs] at h
      obtain ⟨hq, _, hqn, _, _, hl, hu⟩ := h
      rw [hl, hu]
      refine ⟨by positivity, ?_⟩
      apply (div_le_one (by exact_mod_cast hq.trans_le hqn : (0 : ℚ) < n)).mpr
      exact_mod_cast hqn
    | jointRow q n price =>
      simp only [SourceDomainValid, hs] at h
      obtain ⟨hq, _, hqn, _, _, hl, hu⟩ := h
      rw [hl, hu]
      refine ⟨by positivity, ?_⟩
      apply (div_le_one (by exact_mod_cast hq.trans_le hqn : (0 : ℚ) < n)).mpr
      exact_mod_cast hqn
    | singleTail q minimum charge rate remainder =>
      simp only [SourceDomainValid, hs] at h
      obtain ⟨hq, _, hqm, hm, _, hl, hu⟩ := h
      rw [hl, hu]
      refine ⟨by norm_num, ?_⟩
      apply (div_le_one (by norm_num : (0 : ℚ) < 384)).mpr
      exact_mod_cast hqm.trans hm
  exact_mod_cast hrat

theorem Certificates.SourceDomainValid.domain_subset_unit {line : AffineBound} (h : SourceDomainValid line) :
    Set.Icc (line.lower : ℝ) (line.upper : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  have hh := Certificates.SourceDomainValid.domain_unit h
  exact ⟨hh.1.trans ht.1, ht.2.trans hh.2⟩

def scaleJointLine (line : AffineBound) : AffineBound :=
  { line with constant := line.constant / 6, slope := line.slope / 6, source := .singleTrivial }

def singleLines (certificate : Certificate) : List AffineBound :=
  certificate.lines.toList.filter (fun line => !line.source.isJoint)

def jointLines (certificate : Certificate) : List AffineBound :=
  (certificate.lines.toList.filter (fun line => line.source.isJoint)).map scaleJointLine

def singleOracle (certificate : Certificate) : ℝ → ℝ := affineCoverEnvelope (singleLines certificate)
def jointOracle (certificate : Certificate) (t : ℝ) : ℝ := 6 * affineCoverEnvelope (jointLines certificate) t

theorem scaleJointLine_value (line : AffineBound) (t : ℝ) :
    (scaleJointLine line).value t = line.value t / 6 := by
  unfold scaleJointLine AffineBound.value
  push_cast
  ring

theorem scaleJointLine_arithmetic {line : AffineBound} (h : LineEndpointNonneg line) :
    SingleLineArithmetic (scaleJointLine line) := by
  refine ⟨rfl, ?_, ?_⟩
  · convert div_nonneg h.1 (show (0 : ℚ) ≤ 6 by norm_num) using 1 <;> dsimp [scaleJointLine] <;> ring
  · convert div_nonneg h.2 (show (0 : ℚ) ≤ 6 by norm_num) using 1 <;> dsimp [scaleJointLine] <;> ring

theorem singleOracle_unit (certificate : Certificate) (t : ℝ) :
    0 ≤ singleOracle certificate t ∧ singleOracle certificate t ≤ 1 := affineCoverEnvelope_unit _ _

theorem jointOracle_unit (certificate : Certificate) (t : ℝ) :
    0 ≤ jointOracle certificate t ∧ jointOracle certificate t ≤ 6 := by
  have hh := affineCoverEnvelope_unit (jointLines certificate) t
  unfold jointOracle
  constructor <;> linarith

theorem singleOracle_measurable (certificate : Certificate) : Measurable (singleOracle certificate) :=
  affineCoverEnvelope_measurable _

theorem jointOracle_measurable (certificate : Certificate) : Measurable (jointOracle certificate) :=
  (affineCoverEnvelope_measurable _).const_mul _

theorem singleOracle_ae_continuous (certificate : Certificate) :
    ∀ᵐ t ∂volume, ContinuousAt (singleOracle certificate) t := affineCoverEnvelope_ae_continuous _

theorem jointOracle_ae_continuous (certificate : Certificate) :
    ∀ᵐ t ∂volume, ContinuousAt (jointOracle certificate) t := by
  filter_upwards [affineCoverEnvelope_ae_continuous (jointLines certificate)] with t ht
  exact ht.const_mul 6

theorem singleOracle_le {certificate : Certificate} {line : AffineBound}
    (hline : line ∈ certificate.lines.toList) (hkind : line.source.isJoint = false)
    (hnonneg : LineEndpointNonneg line) {t : ℝ} (ht : t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ)) :
    singleOracle certificate t ≤ line.value t := by
  apply affineCoverEnvelope_le _ ⟨hkind, hnonneg⟩ ht
  exact List.mem_filter.mpr ⟨hline, by simp only [hkind, Bool.not_false]⟩

theorem jointOracle_le {certificate : Certificate} {line : AffineBound}
    (hline : line ∈ certificate.lines.toList) (hkind : line.source.isJoint = true)
    (hnonneg : LineEndpointNonneg line) {t : ℝ} (ht : t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ)) :
    jointOracle certificate t ≤ line.value t := by
  have hmem : scaleJointLine line ∈ jointLines certificate :=
    List.mem_map.mpr ⟨line, List.mem_filter.mpr ⟨hline, hkind⟩, rfl⟩
  have hh := affineCoverEnvelope_le hmem (scaleJointLine_arithmetic hnonneg) ht
  have hmul := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 6)
  rw [scaleJointLine_value] at hmul
  dsimp [jointOracle]
  nlinarith only [hmul]

theorem singleOracle_sample_bound {certificate : Certificate} {budget δ : ℝ}
    {q : ℕ} (hq : 0 < q) (hdiv : 960 ∣ q)
    (hprices : ∀ line ∈ certificate.lines.toList, line.source.isJoint = false → SingleLineSound budget line)
    (hδ : 0 ≤ δ) {M : ℕ} (hM : 0 < M) (w : Row M)
    (hw : RealizableRow M (extend w)) (hholes : holeFraction w ≤ budget + δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sampledProfile w q t ≤ singleOracle certificate (samplePoint M q t) + 256 * δ := by
  let scert : Certificate := { certificate with lines := (singleLines certificate).toArray }
  have hs : ∀ line ∈ scert.lines.toList, SingleLineSound budget line := by
    intro line hline
    change line ∈ (singleLines certificate).toArray.toList at hline
    rw [List.toList_toArray] at hline
    obtain ⟨hmem, hkind⟩ := List.mem_filter.mp hline
    exact hprices line hmem (by cases hb : line.source.isJoint <;> simp_all)
  have hh := sampledProfile_le_affineCoverEnvelope_of_dvd hq hdiv hs hδ hM w hw hholes ht
  simpa only [scert, singleOracle, List.toList_toArray] using hh

private theorem affineCoverEnvelope_upper {lines : List AffineBound} {u err t : ℝ}
    (hu : u ≤ 1) (herr : 0 ≤ err)
    (hline : ∀ line ∈ lines, u ≤ domainEnvelope line t + err) :
    u ≤ affineCoverEnvelope lines t + err := by
  induction lines with
  | nil => simpa only [affineCoverEnvelope] using (show u ≤ 1 + err by linarith)
  | cons line rest ih =>
    have hhead := hline line (by simp)
    have htail := ih (fun l hl => hline l (by simp [hl]))
    have hh := le_min (show u - err ≤ domainEnvelope line t by linarith)
      (show u - err ≤ affineCoverEnvelope rest t by linarith)
    change u ≤ min _ _ + err
    linarith only [hh]

theorem jointOracle_sample_bound {certificate : Certificate} {budget δ : ℝ}
    {q : ℕ} (hq : 0 < q) (hdiv : 960 ∣ q)
    (hprices : ∀ line ∈ certificate.lines.toList, line.source.isJoint = true → JointLineSound budget line)
    (hδ : 0 ≤ δ) {M : ℕ} (hM : 0 < M) (w : Row M)
    (hw : RealizableRow M (extend w)) (hholes : holeFraction w ≤ budget + δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((expectedDiscordance w (q * ⌊(M : ℝ) * t / q⌋₊) : ℝ) +
      2 * (expectedDiscordance w (2 * (q * ⌊(M : ℝ) * t / q⌋₊)) : ℝ)) / M ≤
        jointOracle certificate (samplePoint M q t) / 2 + 256 * δ := by
  let gap := q * ⌊(M : ℝ) * t / q⌋₊
  let J : ℝ := 2 * ((expectedDiscordance w gap : ℝ) + 2 * (expectedDiscordance w (2 * gap) : ℝ)) / M
  let u := J / 6
  let err := 256 * δ / 6
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hp := samplePoint_bounds M q hM hq ht.1
  have hgapM : gap ≤ M := by
    dsimp only [gap]
    have hh := (div_le_iff₀ hMReal).mp (hp.2.1.trans ht.2)
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [samplePoint, one_mul] using hh
  have hE : ∀ d : ℕ, (expectedDiscordance w d : ℝ) ≤ M := by
    intro d
    have hh := expectedDiscordance_le_length w d
    have hnat : M - d ≤ M := Nat.sub_le _ _
    exact_mod_cast hh.trans (by exact_mod_cast hnat)
  have hJ : J ≤ 6 := by
    dsimp [J]
    apply (div_le_iff₀ hMReal).mpr
    linarith only [hE gap, hE (2 * gap)]
  have hu : u ≤ 1 := by dsimp [u]; linarith only [hJ]
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hlocal : ∀ line ∈ jointLines certificate,
      u ≤ domainEnvelope line (samplePoint M q t) + err := by
    intro scaled hscaled
    obtain ⟨line, hline, rfl⟩ := List.mem_map.mp hscaled
    obtain ⟨hmem, hkind⟩ := List.mem_filter.mp hline
    by_cases hdom : samplePoint M q t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ)
    · change u ≤ (if samplePoint M q t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ) then
        clippedAffine (scaleJointLine line) (samplePoint M q t) else 1) + err
      rw [if_pos hdom]
      by_cases hg : 0 < gap
      · have hh := hprices line hmem hkind M hM w hw δ hδ hholes gap hg hgapM
          (dvd_trans hdiv (dvd_mul_right q _)) hdom
        change J ≤ line.value (samplePoint M q t) + 256 * δ at hh
        have hvalue : u - err ≤ (scaleJointLine line).value (samplePoint M q t) := by
          rw [scaleJointLine_value]
          dsimp [u, err]
          linarith only [hh]
        have hmin := le_min (show u - err ≤ 1 by linarith only [hu, herr]) hvalue
        have hmax := le_max_right 0 (min 1 ((scaleJointLine line).value (samplePoint M q t)))
        unfold clippedAffine
        linarith only [hmin, hmax]
      · have hz : gap = 0 := by omega
        have hzero : u = 0 := by simp [u, J, hz]
        rw [hzero]
        exact add_nonneg (clippedAffine_unit _ _).1 herr
    · change u ≤ (if samplePoint M q t ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ) then
        clippedAffine (scaleJointLine line) (samplePoint M q t) else 1) + err
      rw [if_neg hdom]
      linarith only [hu, herr]
  have hfold := affineCoverEnvelope_upper hu herr hlocal
  have hfull : J ≤ jointOracle certificate (samplePoint M q t) + 256 * δ := by
    dsimp only [u, err] at hfold
    unfold jointOracle
    linarith only [hfold]
  have heq : J = 2 * (((expectedDiscordance w gap : ℝ) +
      2 * (expectedDiscordance w (2 * gap) : ℝ)) / M) := by dsimp [J]; ring
  rw [heq] at hfull
  change ((expectedDiscordance w gap : ℝ) + 2 * (expectedDiscordance w (2 * gap) : ℝ)) / M ≤ _
  linarith only [hfull, hδ]

theorem certificateProfileBounds_of_oracles {certificate : Certificate} {f : ℝ → ℝ}
    (harithmetic : ArithmeticValid certificate)
    (hnonneg : ∀ line ∈ certificate.lines.toList, LineEndpointNonneg line)
    (hf : ProfileConstraints (singleOracle certificate) (jointOracle certificate) f) :
    CertificateProfileBounds certificate f := by
  refine ⟨hf.measurable, hf.nonneg, hf.le_one, hf.support, ?_⟩
  intro line hline
  have hsubset := Certificates.SourceDomainValid.domain_subset_unit (harithmetic.source_domains line hline)
  cases hkind : line.source.isJoint
  · simp only [hkind, Bool.false_eq_true, ite_false]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hf.single_bound,
      ae_restrict_mem measurableSet_Icc] with t ht htdom
    exact ht.trans (singleOracle_le hline hkind (hnonneg line hline) htdom)
  · simp only [hkind, ite_true]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hf.joint_bound,
      ae_restrict_mem measurableSet_Icc] with t ht htdom
    exact ht.trans (div_le_div_of_nonneg_right (jointOracle_le hline hkind (hnonneg line hline) htdom)
      (by norm_num : (0 : ℝ) ≤ 2))

theorem Certificates.FiniteLineSound.single {budget : ℝ} {line : AffineBound}
    (h : FiniteLineSound budget line) (hkind : line.source.isJoint = false) : SingleLineSound budget line := by
  intro M hM w hw δ hδ hholes gap hgap hgapM hdiv hdom
  have hh := h M hM w hw δ hδ hholes gap hgap hgapM hdiv hdom
  simpa only [finiteLineCount, hkind, Bool.false_eq_true, ite_false] using hh

theorem Certificates.FiniteLineSound.joint {budget : ℝ} {line : AffineBound}
    (h : FiniteLineSound budget line) (hkind : line.source.isJoint = true) : JointLineSound budget line := by
  intro M hM w hw δ hδ hholes gap hgap hgapM hdiv hdom
  have hh := h M hM w hw δ hδ hholes gap hgap hgapM hdiv hdom
  simpa only [finiteLineCount, hkind, ite_true] using hh

theorem RowCutSequence.dyadic_for_certificate {budget lowerBound : ℝ} {K : ℕ}
    (cuts : RowCutSequence budget lowerBound (2 ^ (K + 1) * 960)) (certificate : Certificate)
    (hprices : ∀ line ∈ certificate.lines.toList, FiniteLineSound budget line) :
    Nonempty (DyadicCutSequence (singleOracle certificate) (jointOracle certificate) lowerBound K 960) := by
  let error := fun i => (256 : ℝ) * |cuts.error i|
  have he : Tendsto error atTop (nhds (0 : ℝ)) := by
    simpa only [error, abs_zero, mul_zero] using cuts.error_tendsto.abs.const_mul (256 : ℝ)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto error he).exists_norm_le
  have herrorBound : ∀ i, |error i| ≤ C := fun i => by
    simpa only [Real.norm_eq_abs] using hC (error i) ⟨i, rfl⟩
  have hcompare : ∀ i, cuts.error i ≤ error i := by
    intro i
    dsimp [error]
    nlinarith only [le_abs_self (cuts.error i), abs_nonneg (cuts.error i)]
  have hholes : ∀ i, holeFraction (cuts.row i) ≤ budget + |cuts.error i| := by
    intro i
    exact (cuts.holes i).trans (by linarith only [le_abs_self (cuts.error i)])
  have hsinglePrices : ∀ line ∈ certificate.lines.toList, line.source.isJoint = false → SingleLineSound budget line :=
    fun line hline hkind => Certificates.FiniteLineSound.single (hprices line hline) hkind
  have hjointPrices : ∀ line ∈ certificate.lines.toList, line.source.isJoint = true → JointLineSound budget line :=
    fun line hline hkind => Certificates.FiniteLineSound.joint (hprices line hline) hkind
  refine ⟨{
    length := cuts.length
    row := cuts.row
    error := error
    modulus_pos := by decide
    length_tendsto := cuts.length_tendsto
    length_pos := cuts.length_pos
    error_tendsto := he
    error_bounded := ⟨C, herrorBound⟩
    single_bound := ?_
    joint_bound := ?_
    fine_count := ?_ }⟩
  · intro m hm i
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact singleOracle_sample_bound (certificate := certificate) (budget := budget) (δ := |cuts.error i|)
      (q := 2 ^ m * 960) (M := cuts.length i) (t := t) (by positivity) (dvd_mul_left 960 (2 ^ m))
      hsinglePrices (abs_nonneg _) (cuts.length_pos i) (cuts.row i) (cuts.realizable i) (hholes i) ht
  · intro m hm i
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, error] using
      jointOracle_sample_bound (certificate := certificate) (budget := budget) (δ := |cuts.error i|)
      (q := 2 ^ m * 960) (M := cuts.length i) (t := t) (by positivity) (dvd_mul_left 960 (2 ^ m))
      hjointPrices (abs_nonneg _) (cuts.length_pos i) (cuts.row i) (cuts.realizable i) (hholes i) ht
  · intro i
    exact (show lowerBound - error i ≤ lowerBound - cuts.error i by linarith only [hcompare i]).trans (cuts.pairs i)

theorem jointDifferenceBound_of_certificate {certificate : Certificate} {upper : ℝ}
    (harithmetic : ArithmeticValid certificate)
    (hnonneg : ∀ line ∈ certificate.lines.toList, LineEndpointNonneg line)
    (hprices : ∀ line ∈ certificate.lines.toList, FiniteLineSound (certificate.budget : ℝ) line)
    (hupper : (certificate.bound : ℝ) ≤ upper) :
    JointDifferenceBound (certificate.budget : ℝ) upper := by
  intro lowerBound hcuts
  have hdyadic : ∀ K : ℕ, Nonempty
      (DyadicCutSequence (singleOracle certificate) (jointOracle certificate) lowerBound K 960) := by
    intro K
    exact (Classical.choice (hcuts K)).dyadic_for_certificate certificate hprices
  have hsingleBound : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |singleOracle certificate t| ≤ C := by
    refine ⟨1, fun t ht => ?_⟩
    rw [abs_of_nonneg (singleOracle_unit certificate t).1]
    exact (singleOracle_unit certificate t).2
  have hjointBound : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |jointOracle certificate t| ≤ C := by
    refine ⟨6, fun t ht => ?_⟩
    rw [abs_of_nonneg (jointOracle_unit certificate t).1]
    exact (jointOracle_unit certificate t).2
  obtain ⟨f, hf, hmass⟩ := hasAveragedProfile_of_cut_sequences
    (singleOracle certificate) (jointOracle certificate) lowerBound 960
    (singleOracle_measurable _) (jointOracle_measurable _)
    (ae_restrict_of_ae (singleOracle_ae_continuous _)) (ae_restrict_of_ae (jointOracle_ae_continuous _))
    hsingleBound hjointBound hdyadic
  have hprofile := certificateProfileBounds_of_oracles harithmetic hnonneg hf
  exact hmass.trans ((certificate_profileMass_le_bound harithmetic hprofile).trans hupper)

theorem jointDifferenceBounds_of_line_sound
    (hupper : ∀ line ∈ upperDensityCertificate.lines.toList,
      FiniteLineSound (upperDensityCertificate.budget : ℝ) line)
    (hlower : ∀ line ∈ lowerDensityCertificate.lines.toList,
      FiniteLineSound (lowerDensityCertificate.budget : ℝ) line) : JointDifferenceBounds := by
  constructor
  · have hh := jointDifferenceBound_of_certificate upperDensityCertificate_valid
      upperDensityCertificate_line_nonnegative hupper
      (show (upperDensityCertificate.bound : ℝ) ≤ (463062 / 1000000 : ℝ) by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr upperDensityCertificate_bound.le)
    simpa only [upperDensityCertificate, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hh
  · have hh := jointDifferenceBound_of_certificate lowerDensityCertificate_valid
      lowerDensityCertificate_line_nonnegative hlower
      (show (lowerDensityCertificate.bound : ℝ) ≤ (493890 / 1000000 : ℝ) by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr lowerDensityCertificate_bound.le)
    simpa only [lowerDensityCertificate, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hh

end
end Erdos197Density
