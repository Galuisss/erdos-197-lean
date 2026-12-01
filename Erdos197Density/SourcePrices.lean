import Erdos197Density.Rows.PriceDAG
import Erdos197Density.Rows.RealPrices
import Erdos197Density.CertificateProfile

/-! Prices attached to the affine sources selected by the numerical certificates. -/

namespace Erdos197Density.Certificates

open Rows

inductive SourcePriceRule where
  | trivial
  | row (left right : ℕ)
  | tail (width inputPrice : ℕ) (support : ℕ → ℕ)

def checkRowSource (prices : PriceWitness) (budget : ℚ) (line : AffineBound)
    (kind : ScoreKind) (gap n price left right : ℕ) : Bool :=
  let a := prices.entry left
  let b := prices.entry right
  decide (left < prices.size ∧ right < prices.size ∧ a.kind = kind ∧ b.kind = kind ∧
    a.gap = gap ∧ b.gap = gap ∧ a.length = n ∧ b.length = n + 1 ∧
    a.price = price ∧ b.price = price ∧
    line.constant = ((b.intercept : ℚ) - a.intercept + price * budget) / 4 ∧
    line.slope = (((n + 1 : ℕ) : ℚ) * a.intercept - (n : ℚ) * b.intercept) / (4 * gap))

def checkSourcePrice (prices : PriceWitness) (budget : ℚ) (line : AffineBound)
    (rule : SourcePriceRule) : Bool :=
  match line.source, rule with
  | .singleTrivial, .trivial | .jointTrivial _, .trivial => true
  | .singleRow q n price, .row left right => checkRowSource prices budget line .single q n price left right
  | .jointRow q n price, .row left right => checkRowSource prices budget line .joint q n price left right
  | .singleTail q minimum charge rate remainder, .tail width inputPrice support =>
      let old := fun j => (prices.entry (support j)).intercept
      decide (0 < width ∧ minimum = q + width ∧ charge ≤ 256 ∧
        charge = longCharge inputPrice width q ∧ rate = longRate old width ∧
        remainder = longRemainder old width ∧ line.constant = rate + charge * budget ∧
        line.slope = remainder / q - rate) &&
      (List.range width).all fun j =>
        let e := prices.entry (support (j + 1))
        decide (support (j + 1) < prices.size ∧ e.kind = .single ∧ e.gap = q ∧
          e.length = q + (j + 1) ∧ e.price = inputPrice)
  | _, _ => false

noncomputable def finiteLineCount {length : ℕ} (joint : Bool) (w : Row length) (gap : ℕ) : ℝ :=
  if joint then
    2 * ((expectedDiscordance w gap : ℝ) + 2 * (expectedDiscordance w (2 * gap) : ℝ)) / length
  else (expectedDiscordance w gap : ℝ) / length

def FiniteLineSound (budget : ℝ) (line : AffineBound) : Prop :=
  ∀ M, 0 < M → ∀ w : Row M, RealizableRow M (extend w) →
    ∀ δ : ℝ, 0 ≤ δ → holeFraction w ≤ budget + δ →
      ∀ gap, 0 < gap → gap ≤ M → 960 ∣ gap →
        (gap : ℝ) / M ∈ Set.Icc (line.lower : ℝ) (line.upper : ℝ) →
          finiteLineCount line.source.isJoint w gap ≤ line.value ((gap : ℝ) / M) + 256 * δ

theorem checkRowSource_sound {prices : PriceWitness} {budget : ℚ} {line : AffineBound}
    {kind : ScoreKind} {gap n price left right : ℕ}
    (hvalid : ∀ i, i < prices.size → (prices.entry i).Valid)
    (hcheck : checkRowSource prices budget line kind gap n price left right = true) :
    IntegerPriceBound kind gap n (prices.entry left).intercept price ∧
      IntegerPriceBound kind gap (n + 1) (prices.entry right).intercept price ∧
      line.constant = (((prices.entry right).intercept : ℚ) - (prices.entry left).intercept + price * budget) / 4 ∧
      line.slope = (((n + 1 : ℕ) : ℚ) * (prices.entry left).intercept -
        (n : ℚ) * (prices.entry right).intercept) / (4 * gap) := by
  obtain ⟨hl, hr, hka, hkb, hqa, hqb, hna, hnb, hpa, hpb, hc, hs⟩ := of_decide_eq_true hcheck
  have ha := hvalid left hl
  have hb := hvalid right hr
  change IntegerPriceBound (prices.entry left).kind (prices.entry left).gap
    (prices.entry left).length (prices.entry left).intercept (prices.entry left).price at ha
  change IntegerPriceBound (prices.entry right).kind (prices.entry right).gap
    (prices.entry right).length (prices.entry right).intercept (prices.entry right).price at hb
  rw [hka, hqa, hna, hpa] at ha
  rw [hkb, hqb, hnb, hpb] at hb
  exact ⟨ha, hb, hc, hs⟩

theorem finite_discordance_trivial {length : ℕ} (w : Row length) (hlength : 0 < length)
    {gap : ℕ} (hgap : gap ≤ length) :
    (expectedDiscordance w gap : ℝ) / length ≤ 1 - (gap : ℝ) / length := by
  have hb : (expectedDiscordance w gap : ℝ) ≤ (length : ℝ) - gap := by
    have h := (Rat.cast_le (K := ℝ)).mpr (expectedDiscordance_le_length w gap)
    simpa only [Rat.cast_natCast, Nat.cast_sub hgap, Rat.cast_sub] using h
  have hM : (0 : ℝ) < length := by exact_mod_cast hlength
  apply (div_le_iff₀ hM).mpr
  field_simp
  nlinarith only [hb]

theorem finite_joint_trivial_low {length : ℕ} (w : Row length) (hlength : 0 < length)
    {gap : ℕ} (hgap : gap ≤ length) (hhalf : (gap : ℝ) / length ≤ 1 / 2) :
    finiteLineCount true w gap ≤ 6 - 10 * ((gap : ℝ) / length) := by
  have hM : (0 : ℝ) < length := by exact_mod_cast hlength
  have hh : 2 * gap ≤ length := by
    have h := (div_le_iff₀ hM).mp hhalf
    exact_mod_cast (by linarith : (2 : ℝ) * gap ≤ length)
  have h₁ := finite_discordance_trivial w hlength hgap
  have h₂ := finite_discordance_trivial w hlength hh
  simp only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at h₂
  unfold finiteLineCount
  simp only [↓reduceIte]
  calc
    _ = 2 * ((expectedDiscordance w gap : ℝ) / length) +
      4 * ((expectedDiscordance w (2 * gap) : ℝ) / length) := by ring
    _ ≤ _ := by nlinarith only [h₁, h₂]

theorem finite_joint_trivial_high {length : ℕ} (w : Row length) (hlength : 0 < length)
    {gap : ℕ} (hgap : gap ≤ length) (hhalf : 1 / 2 ≤ (gap : ℝ) / length) :
    finiteLineCount true w gap ≤ 2 - 2 * ((gap : ℝ) / length) := by
  have hM : (0 : ℝ) < length := by exact_mod_cast hlength
  have hh : length ≤ 2 * gap := by
    have h := (le_div_iff₀ hM).mp hhalf
    exact_mod_cast (by linarith : (length : ℝ) ≤ 2 * gap)
  have h₁ := finite_discordance_trivial w hlength hgap
  simp only [finiteLineCount, ↓reduceIte, expectedDiscordance_eq_zero_of_le w hh,
    Rat.cast_zero, mul_zero, add_zero]
  calc
    _ = 2 * ((expectedDiscordance w gap : ℝ) / length) := by ring
    _ ≤ _ := by linarith

theorem row_source_finiteLineSound {budget : ℚ} {line : AffineBound}
    (joint : Bool) {q n price low high : ℕ}
    (hkind : line.source.isJoint = joint) (hq : 0 < q) (hqQ : q ∣ 960)
    (hn : 0 < n) (hp : price ≤ 256)
    (hlower : line.lower = (q : ℚ) / (n + 1)) (hupper : line.upper = (q : ℚ) / n)
    (hc : line.constant = ((high : ℚ) - low + price * budget) / 4)
    (hs : line.slope = (((n + 1 : ℕ) : ℚ) * low - (n : ℚ) * high) / (4 * q))
    (hlow : IntegerPriceBound (if joint then .joint else .single) q n low price)
    (hhigh : IntegerPriceBound (if joint then .joint else .single) q (n + 1) high price) :
    FiniteLineSound (budget : ℝ) line := by
  intro M hM w hw δ hδ hholes difference hdifference _ hdvd ht
  obtain ⟨d, he⟩ := Nat.dvd_trans hqQ hdvd
  have he' : difference = d * q := by simpa only [Nat.mul_comm] using he
  rw [he'] at hdifference ht ⊢
  have hd : 0 < d := Nat.pos_of_mul_pos_right hdifference
  have hlo : (q : ℝ) / (n + 1) ≤ (((d * q : ℕ) : ℝ) / M) := by
    simpa only [hlower, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_one, Nat.cast_one] using ht.1
  have hhi : (((d * q : ℕ) : ℝ) / M) ≤ (q : ℝ) / n := by
    simpa only [hupper, Rat.cast_div, Rat.cast_natCast] using ht.2
  have hinterval := row_ratio_interval hM hq hn hlo hhi
  have hb : finiteLineCount joint w (d * q) ≤
      ((high : ℝ) - low) / 4 +
        (((n + 1 : ℕ) : ℝ) * low - (n : ℝ) * high) / (4 * q) *
          (((d * q : ℕ) : ℝ) / M) + (price : ℝ) / 4 * holeFraction w := by
    cases joint
    · exact finite_single_interval_real hq hM hd hinterval.1 hinterval.2 hlow hhigh w hw
    · exact finite_joint_interval_real hq hM hd hinterval.1 hinterval.2 hlow hhigh w hw
  have hpR : (price : ℝ) ≤ 256 := by exact_mod_cast hp
  have hfee := hole_charge_error w hδ (by positivity : (0 : ℝ) ≤ (price : ℝ) / 4)
    (by linarith : (price : ℝ) / 4 ≤ 256) hholes
  rw [hkind, AffineBound.value, hc, hs]
  push_cast
  push_cast at hb
  nlinarith only [hb, hfee]

theorem tail_source_finiteLineSound {budget : ℚ} {line : AffineBound}
    {q minimum : ℕ} {charge rate remainder : ℚ}
    (hkind : line.source.isJoint = false) (hq : 0 < q) (hqQ : q ∣ 960)
    (hminimum : q ≤ minimum) (hmax : minimum ≤ 384)
    (hcharge : 0 ≤ charge) (hchargeCap : charge ≤ 256)
    (hupper : line.upper = (q : ℚ) / 384)
    (hc : line.constant = rate + charge * budget) (hs : line.slope = remainder / q - rate)
    (hprices : LongPriceBound q minimum rate remainder charge) :
    FiniteLineSound (budget : ℝ) line := by
  intro M hM w hw δ hδ hholes difference hdifference _ hdvd ht
  obtain ⟨d, he⟩ := Nat.dvd_trans hqQ hdvd
  have he' : difference = d * q := by simpa only [Nat.mul_comm] using he
  rw [he'] at hdifference ht ⊢
  have hd : 0 < d := Nat.pos_of_mul_pos_right hdifference
  have hhi : (((d * q : ℕ) : ℝ) / M) ≤ (q : ℝ) / 384 := by
    simpa only [hupper, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using ht.2
  have hbig := row_ratio_upper hM hq (by omega : 0 < 384) hhi
  have hsize : d * minimum ≤ M := by
    calc
      _ ≤ d * 384 := Nat.mul_le_mul_left d hmax
      _ = 384 * d := Nat.mul_comm _ _
      _ ≤ M := hbig
  have hb := finite_single_tail_real hq hM hd hminimum hsize hprices w hw
  have hfee := hole_charge_error w (charge := (charge : ℝ)) hδ
    (by exact_mod_cast hcharge) (by exact_mod_cast hchargeCap) hholes
  rw [hkind, finiteLineCount, AffineBound.value, hc, hs]
  push_cast
  push_cast at hb
  nlinarith only [hb, hfee]

theorem checkSourcePrice_sound {prices : PriceWitness} {budget : ℚ} {line : AffineBound}
    {rule : SourcePriceRule} (hvalid : ∀ i, i < prices.size → (prices.entry i).Valid)
    (hdom : SourceDomainValid line) (hcheck : checkSourcePrice prices budget line rule = true) :
    FiniteLineSound (budget : ℝ) line := by
  cases hsource : line.source with
  | singleTrivial =>
    have hd : line.constant = 1 ∧ line.slope = -1 ∧ line.lower = 0 ∧ line.upper = 1 := by
      simpa only [SourceDomainValid, hsource] using hdom
    intro M hM w _ δ hδ _ difference _ hdiff _ _
    have hb := finite_discordance_trivial w hM hdiff
    simp only [hsource, Source.isJoint, finiteLineCount, Bool.false_eq_true, ↓reduceIte, AffineBound.value, hd.1, hd.2.1,
      Rat.cast_one, Rat.cast_neg, mul_neg_one, neg_mul, one_mul]
    nlinarith only [hb, hδ]
  | jointTrivial upperHalf =>
    cases upperHalf
    · have hd : line.constant = 6 ∧ line.slope = -10 ∧ line.lower = 0 ∧ line.upper = 1 / 2 := by
        simpa only [SourceDomainValid, hsource, Bool.false_eq_true, ↓reduceIte] using hdom
      intro M hM w _ δ hδ _ difference _ hdiff _ ht
      have hh : (difference : ℝ) / M ≤ 1 / 2 := by
        simpa only [hd.2.2.2, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using ht.2
      have hb := finite_joint_trivial_low w hM hdiff hh
      simp only [hsource, Source.isJoint, AffineBound.value, hd.1, hd.2.1, Rat.cast_ofNat, Rat.cast_neg]
      nlinarith only [hb, hδ]
    · have hd : line.constant = 2 ∧ line.slope = -2 ∧ line.lower = 1 / 2 ∧ line.upper = 1 := by
        simpa only [SourceDomainValid, hsource, ↓reduceIte] using hdom
      intro M hM w _ δ hδ _ difference _ hdiff _ ht
      have hh : 1 / 2 ≤ (difference : ℝ) / M := by
        simpa only [hd.2.2.1, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using ht.1
      have hb := finite_joint_trivial_high w hM hdiff hh
      simp only [hsource, Source.isJoint, AffineBound.value, hd.1, hd.2.1, Rat.cast_ofNat, Rat.cast_neg]
      nlinarith only [hb, hδ]
  | singleRow q n price =>
    cases rule with
    | trivial => simp only [checkSourcePrice, hsource, Bool.false_eq_true] at hcheck
    | tail _ _ _ => simp only [checkSourcePrice, hsource, Bool.false_eq_true] at hcheck
    | row left right =>
      have hd := hdom
      simp only [SourceDomainValid, hsource] at hd
      obtain ⟨hq, hdiv, hqn, _, hp, hlo, hhi⟩ := hd
      have hc := checkRowSource_sound hvalid (by simpa only [checkSourcePrice, hsource] using hcheck)
      exact row_source_finiteLineSound false (by simp [hsource, Source.isJoint]) hq
        (Nat.dvd_of_mod_eq_zero hdiv) (by omega) hp hlo hhi hc.2.2.1 hc.2.2.2 hc.1 hc.2.1
  | jointRow q n price =>
    cases rule with
    | trivial => simp only [checkSourcePrice, hsource, Bool.false_eq_true] at hcheck
    | tail _ _ _ => simp only [checkSourcePrice, hsource, Bool.false_eq_true] at hcheck
    | row left right =>
      have hd := hdom
      simp only [SourceDomainValid, hsource] at hd
      obtain ⟨hq, hdiv, hqn, _, hp, hlo, hhi⟩ := hd
      have hc := checkRowSource_sound hvalid (by simpa only [checkSourcePrice, hsource] using hcheck)
      exact row_source_finiteLineSound true (by simp [hsource, Source.isJoint]) hq
        (Nat.dvd_of_mod_eq_zero hdiv) (by omega) hp hlo hhi hc.2.2.1 hc.2.2.2 hc.1 hc.2.1
  | singleTail q minimum charge rate remainder =>
    cases rule with
    | trivial => simp only [checkSourcePrice, hsource, Bool.false_eq_true] at hcheck
    | row _ _ => simp only [checkSourcePrice, hsource, Bool.false_eq_true] at hcheck
    | tail width inputPrice support =>
      have hd := hdom
      simp only [SourceDomainValid, hsource] at hd
      obtain ⟨hq, hdiv, hminimum, hmax, hcharge, _, hupper⟩ := hd
      have hc : checkSourcePrice prices budget line (.tail width inputPrice support) = true := hcheck
      simp only [checkSourcePrice, hsource] at hc
      obtain ⟨hparameters, hsupport⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hwidth, hminimumEq, hchargeCap, hchargeEq, hrate, hremainder, hconstant, hslope⟩ :=
        of_decide_eq_true hparameters
      have hprevious (j : ℕ) (hj : 0 < j) (hjwidth : j ≤ width) :
          QuarterPriceBound q (q + j) (prices.entry (support j)).intercept inputPrice := by
        have hs := of_decide_eq_true (List.all_eq_true.mp hsupport (j - 1)
          (List.mem_range.mpr (by omega)))
        have hj' : j - 1 + 1 = j := by omega
        rw [hj'] at hs
        obtain ⟨hi, hk, hg, hn, hp⟩ := hs
        have hv := hvalid (support j) hi
        change IntegerPriceBound (prices.entry (support j)).kind (prices.entry (support j)).gap
          (prices.entry (support j)).length (prices.entry (support j)).intercept
          (prices.entry (support j)).price at hv
        simpa only [hk, hg, hn, hp, IntegerPriceBound, QuarterPriceBound, indexIntegerScore] using hv
      have hlong := longPriceBound_of_quarter (fun j => (prices.entry (support j)).intercept)
        hwidth hprevious
      rw [← hminimumEq, ← hchargeEq, ← hrate, ← hremainder] at hlong
      exact tail_source_finiteLineSound (by simp [hsource, Source.isJoint]) hq
        (Nat.dvd_of_mod_eq_zero hdiv) hminimum hmax hcharge hchargeCap hupper hconstant hslope hlong

def checkSourceLine (prices : PriceWitness) (budget : ℚ) (line : AffineBound)
    (rule : SourcePriceRule) : Bool :=
  decide (SourceDomainValid line) && checkSourcePrice prices budget line rule

theorem checkSourceLine_sound {prices : PriceWitness} {budget : ℚ} {line : AffineBound}
    {rule : SourcePriceRule} (hvalid : ∀ i, i < prices.size → (prices.entry i).Valid)
    (hcheck : checkSourceLine prices budget line rule = true) :
    FiniteLineSound (budget : ℝ) line := by
  obtain ⟨hd, hp⟩ := Bool.and_eq_true_iff.mp hcheck
  exact checkSourcePrice_sound hvalid (of_decide_eq_true hd) hp

def checkCertificateSourceLine (prices : PriceWitness) (certificate : Certificate)
    (rules : ℕ → SourcePriceRule) (index : ℕ) : Bool :=
  match certificate.lines[index]? with
  | none => false
  | some line => checkSourceLine prices certificate.budget line (rules index)

theorem certificateSourceLines_sound {prices : PriceWitness} {certificate : Certificate}
    {rules : ℕ → SourcePriceRule}
    (hvalid : ∀ i, i < prices.size → (prices.entry i).Valid)
    (hcheck : ∀ i, i < certificate.lines.size →
      checkCertificateSourceLine prices certificate rules i = true) :
    ∀ line ∈ certificate.lines.toList, FiniteLineSound (certificate.budget : ℝ) line := by
  intro line hline
  obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hline)
  have hc := hcheck i hi
  rw [checkCertificateSourceLine, Array.getElem?_eq_getElem hi, he] at hc
  exact checkSourceLine_sound hvalid hc

end Erdos197Density.Certificates
