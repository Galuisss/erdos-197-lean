import Erdos197Density

#print axioms Erdos197Density.construction
#print axioms Erdos197Density.window_density_gap
#print axioms Erdos197Density.doubling_sharpness
#print axioms Erdos197Density.Rows.reducedShortBounds_valid
#print axioms Erdos197Density.Rows.CompleteBatch.completeInputs
#print axioms Erdos197Density.difference_estimates
example : Erdos197Density.DensityStatement := Erdos197Density.density_bounds
example : Erdos197Density.alpha ≤ 39 / 41 := Erdos197Density.density_bounds.2.1
example : Erdos197Density.beta ≤ 17 / 18 := Erdos197Density.density_bounds.2.2.2.1
#print axioms Erdos197Density.density_bounds
