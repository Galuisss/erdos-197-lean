import Erdos197Density.Basic

/-! Exact rational witnesses for the joint difference certificates. -/

namespace Erdos197Density.Certificates

inductive Source where
  | singleTrivial
  | jointTrivial (upperHalf : Bool)
  | singleRow (q n price : ℕ)
  | jointRow (q n price : ℕ)
  | singleTail (q minimum : ℕ) (charge rate remainder : ℚ)
  deriving DecidableEq

structure AffineBound where
  constant : ℚ
  slope : ℚ
  lower : ℚ
  upper : ℚ
  source : Source
  deriving DecidableEq

structure CoverTerm where
  joint : Bool
  level : ℕ
  lineIndex : ℕ
  deriving DecidableEq

structure CertificateCell where
  lower : ℚ
  upper : ℚ
  constant : ℚ
  slope : ℚ
  cover : List CoverTerm
  deriving DecidableEq

structure Certificate where
  budget : ℚ
  levels : ℕ
  lines : Array AffineBound
  cells : List CertificateCell
  integrated : ℚ
  tail : ℚ
  bound : ℚ
  deriving DecidableEq

end Erdos197Density.Certificates
