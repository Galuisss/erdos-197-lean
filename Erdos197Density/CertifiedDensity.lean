import Erdos197Density.RequiredNumericBounds
import Erdos197Density.Rows.ShortProduction.Verified
import Erdos197Density.NumericalAssembly

namespace Erdos197Density

theorem difference_estimates : DiscordanceStatement ∧ JointDifferenceBounds :=
  numericBounds_of_reducedShortRows Rows.reducedShortBounds_valid

/-- The density bounds and the doubling-scale conclusion from the verified row certificates. -/
theorem density_bounds : DensityStatement :=
  densityStatement_of_differenceBounds difference_estimates.1 difference_estimates.2

end Erdos197Density
