import Erdos197Density.Basic

/-! The common analytic profile used by modulus averaging and joint certificates. -/

namespace Erdos197Density

open MeasureTheory

/-- The single and joint envelopes bound the same nonnegative difference profile. -/
structure ProfileConstraints (single joint f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ t, 0 ≤ f t
  le_one : ∀ t, f t ≤ 1
  support : ∀ t, t ∉ Set.Icc 0 1 → f t = 0
  single_bound : ∀ᵐ t ∂volume.restrict (Set.Icc 0 1), f t ≤ single t
  joint_bound : ∀ᵐ t ∂volume.restrict (Set.Icc 0 1),
    f t + 2 * f (2 * t) ≤ joint t / 2

noncomputable def profileMass (f : ℝ → ℝ) : ℝ :=
  2 * ∫ t in Set.Icc (0 : ℝ) 1, f t

def HasAveragedProfile (single joint : ℝ → ℝ) (lowerBound : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ProfileConstraints single joint f ∧ lowerBound ≤ profileMass f

/-- A finite chain of profiles on successive dyadic moduli at the same cut. -/
structure FiniteProfileChain (single joint : ℝ → ℝ) (lowerBound : ℝ)
    (K : ℕ) (z : ℕ → ℝ → ℝ) : Prop where
  measurable : ∀ m, m ≤ K + 1 → Measurable (z m)
  unit : ∀ m, m ≤ K + 1 → ∀ t, 0 ≤ z m t ∧ z m t ≤ 1
  support : ∀ m, m ≤ K + 1 → ∀ t, t ∉ Set.Icc 0 1 → z m t = 0
  single_bound : ∀ m, m ≤ K →
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 1), z m t ≤ single t
  joint_bound : ∀ m, m ≤ K →
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 1),
      z m t + 2 * z (m + 1) (2 * t) ≤ joint t / 2
  mass : ∀ m, m ≤ K → lowerBound ≤ profileMass (z m)

/-- Sampled envelopes converge with a common integrable bound on the unit interval. -/
structure ProfileEnvelopeLimit (limit : ℝ → ℝ) (upper : ℕ → ℝ → ℝ) : Prop where
  measurable : ∀ n, Measurable (upper n)
  dominated : ∃ domination : ℝ → ℝ,
    IntegrableOn domination (Set.Icc (0 : ℝ) 1) ∧
      ∀ n, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ‖upper n t‖ ≤ domination t
  convergence : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
    Filter.Tendsto (fun n => upper n t) Filter.atTop (nhds (limit t))

end Erdos197Density
