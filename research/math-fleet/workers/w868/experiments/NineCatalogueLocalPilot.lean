module
prelude
public import W868Draft.NineCatalogueBoolean

set_option maxRecDepth 65536

@[expose] public section

namespace W868.NineCatalogue.LocalPilot

open W868.SevenFamily

def targets : Array Nat := #[66623651847,67652440577,68318960288]
def table (i : Fin 3) : Nat := targets[i.val]?.getD 0

def terminalWords : Array Nat := #[5388,100673,106817,107585,149905,156049,156817,366657,368961,369729,432145,432193,434449,434497,435217,435265,627265,628801,631873,676369,677905,680977]
def terminal (i : Fin 22) : Nat := terminalWords[i.val]?.getD 0

def routes : Array Nat := #[12,36,36,36,12,72,72,72,36,36,36,36,72,72,72,72,12,72,72,72,12,72,72,72,72,72,72,72,72,72,72,72,12,36,36,36,12,68,68,68,36,36,36,36,68,68,68,68,12,32,32,32,12,64,64,64,0,0,0,0,0,0,0,0,12,36,36,36,12,84,84,84,36,36,36,36,8,84,84,84,12,28,28,28,12,84,84,84,28,28,28,28,4,84,84,84,12,36,36,36,12,56,80,80,36,36,36,36,8,56,80,80,12,32,32,32,12,48,76,76,0,0,0,0,0,0,0,0,12,72,72,72,12,72,72,72,72,72,72,72,72,72,72,72,12,72,72,72,12,72,72,72,72,72,72,72,72,72,72,72,12,60,60,60,12,68,68,68,60,60,60,60,68,68,68,68,12,52,52,52,12,64,64,64,0,0,0,0,0,0,0,0,12,60,60,60,12,56,24,163668078779931725245120514,60,60,60,60,8,56,20,162378705479859960569659398,12,44,44,44,12,40,24,162380642388005292258557958,44,44,44,44,4,40,16,161091545789159311233318922,12,60,60,60,12,56,24,162407205699489026197880838,60,60,60,60,8,56,20,161122536319220735466012682,12,52,52,52,12,48,24,161124196526188468837220362,0,0,0,0,0,0,0,0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem terminalsChecked : every 22 (fun i =>
    terminalCheck true 8 6480388 (terminalWords[i]?.getD 0)) = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rowsChecked : every 256 (fun m =>
    fastRowCheck 8 6480388 m 2 21
      table terminal (routes[m]?.getD 0)) = true := by rfl

theorem terminalValid (i : Fin 22) : TerminalValid true 8 6480388 (terminal i) :=
  terminalCheck_sound (every_sound terminalsChecked i.val i.isLt)

theorem complete (m : Fin 256) : HasFour (extension 8 6480388 m.val) ∨
    ThreeColourable (extension 8 6480388 m.val) ∨
    ∃ i, Represents (bits (table i)) (extension 8 6480388 m.val) := by
  have rows := fastRowCheck_sound (every_sound rowsChecked m.val m.isLt)
  rcases checked_fast_row terminalValid rows with four | three | representative
  · exact Or.inl four
  · exact Or.inr (Or.inl three.2)
  · exact Or.inr (Or.inr representative)

end W868.NineCatalogue.LocalPilot

#print axioms W868.NineCatalogue.LocalPilot.terminalsChecked
#print axioms W868.NineCatalogue.LocalPilot.rowsChecked
#print axioms W868.NineCatalogue.LocalPilot.complete
