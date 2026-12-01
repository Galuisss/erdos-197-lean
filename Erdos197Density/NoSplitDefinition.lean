import Erdos197Density.Construction

/-! The one-leaf variant uses the same selection and height timetable. -/

namespace Erdos197Density.PhaseGrid

def noSplitEvolution : PhaseEvolution where
  phases := fun _ => {1}
  middleChild := fun _ => none

end Erdos197Density.PhaseGrid
