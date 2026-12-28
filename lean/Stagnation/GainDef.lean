import Stagnation.Equations

namespace Stagnation
/-- Single-frequency gain in physical field components on the full line. -/
noncomputable def gain (P S k t : ℝ) : ℝ := ‖Wave.evolution P S k t‖
end Stagnation
