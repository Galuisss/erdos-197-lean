import Erdos197Density.NumericWindowCuts
import Erdos197Density.AlphaCuts
import Erdos197Density.BetaCuts
import Erdos197Density.DensityAssembly

namespace Erdos197Density

/-- The finite difference estimates imply the public upper and lower density bounds. -/
theorem densityStatement_of_differenceBounds (hdiscordance : DiscordanceStatement)
    (hjoint : JointDifferenceBounds) : DensityStatement := by
  have hwindows := explicitWindowStatement_of_discordance hdiscordance
  have halpha := alpha_le_of_window_and_jointDifferenceBound hwindows hjoint.1
  have hdoubling := doublingDensityStatement_of_joint_bound halpha hjoint.2
  exact ⟨alpha_lower_bound, halpha, beta_lower_bound,
    beta_le_of_doubling_density hdoubling, hdoubling⟩

end Erdos197Density
