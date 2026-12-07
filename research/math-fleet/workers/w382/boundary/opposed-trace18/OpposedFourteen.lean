import OpposedDifferencePacking

namespace Erdos142Interval90.OpposedDifferences

set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- Each row gives one menu of admissible common differences. -/
def Meets (D : List Nat) (menus : List (List Nat)) : Prop :=
  ∀ m ∈ menus, ∃ d ∈ m, d ∈ D

/-- Split on which common difference meets the first outstanding menu. -/
def possible : Nat → List (List Nat) → Bool
  | 0, menus => menus.isEmpty
  | _ + 1, [] => true
  | k + 1, m :: ms => m.any (fun d => possible k (ms.filter (fun s => !s.contains d)))

theorem possible_of_meets {D : List Nat} {menus : List (List Nat)} (k : Nat)
    (len : D.length ≤ k) (hit : Meets D menus) : possible k menus = true := by
  induction k generalizing D menus with
  | zero =>
    cases menus with
    | nil => rfl
    | cons m ms =>
      obtain ⟨d,_,mem⟩ := hit m (by simp)
      have nonempty : D ≠ [] := by intro e; simp [e] at mem
      cases D with
      | nil => exact False.elim (nonempty rfl)
      | cons a as => simp at len
  | succ k ih =>
    cases menus with
    | nil => rfl
    | cons m ms =>
      obtain ⟨d,choice,mem⟩ := hit m (by simp)
      apply List.any_eq_true.mpr
      refine ⟨d,choice,ih (D := D.erase d) ?_ ?_⟩
      · rw [List.length_erase_of_mem mem]
        omega
      · intro row keep
        have pair := List.mem_filter.mp keep
        have absent : d ∉ row := by simpa using pair.2
        obtain ⟨x,inside,selected⟩ := hit row (by simp [pair.1])
        have ne : x ≠ d := fun eq => absent (eq ▸ inside)
        exact ⟨x,inside,(List.mem_erase_of_ne ne).mpr selected⟩

def separatingBoards : List Sample := [
  ⟨1037990836568793236066642103,[5]⟩,
  ⟨1055298868892630324751743159,[19]⟩,
  ⟨1037990836604026807030766135,[20]⟩,
  ⟨1146612644380029238596712631,[23]⟩,
  ⟨1147488597582887149472198094,[24]⟩,
  ⟨1146574865448166281435003063,[25]⟩,
  ⟨885924659107591675207342647,[4,17]⟩,
  ⟨1143235712776443064421845911,[7,29]⟩,
  ⟨1149720952356383698654658999,[28,29]⟩,
  ⟨1149720939184935087669523885,[3,12,21]⟩,
  ⟨1061739955424750210446899383,[10,13,22]⟩,
  ⟨1066916489027426701292976311,[6,14,22]⟩,
  ⟨1064730429880821095225997495,[2,9,26]⟩,
  ⟨1142912790240945690362632375,[6,14,26]⟩,
  ⟨1056730736882862250423498157,[15,16,27]⟩,
  ⟨1146621950945682968324746555,[8,22,28]⟩,
  ⟨1067805617357068825578474299,[1,6,10,18]⟩,
  ⟨1146493823324240291669083959,[8,10,26,28]⟩,
  ⟨1143197271388751730794682551,[7,9,13,14,18]⟩,
  ⟨895402656343172157252638439,[9,10,11,13,28]⟩]

private theorem checked_separators : separatingBoards.all checked = true := by decide +kernel
private theorem no_thirteen : possible 13 (separatingBoards.map Sample.steps) = false := by decide +kernel

theorem fourteen_differences {D : List Nat}
    (covers : ∀ w, Opposed w → ∃ a d, Window w a d ∧ d ∈ D) :
    14 ≤ D.eraseDups.length := by
  by_contra tooFew
  have h := possible_of_meets (D := D.eraseDups)
    (menus := separatingBoards.map Sample.steps) 13 (by omega) (by
      intro m member
      obtain ⟨r,sampled,eq⟩ := List.mem_map.mp member
      subst m
      have physical := facts (List.all_eq_true.mp checked_separators r sampled)
      obtain ⟨a,d,on,paid⟩ := covers r.word physical.1
      exact ⟨d,physical.2 a d on,List.mem_eraseDups.mpr paid⟩)
  exact Bool.noConfusion (no_thirteen.symm.trans h)

/-- This 41-point board avoids every progression of positive difference at most 27. -/
def terminalBoard : Nat := 1149720952356383698654658999

theorem terminal_shape : Opposed terminalBoard := by
  have ok : checked ⟨terminalBoard,[28,29]⟩ = true := by decide +kernel
  exact (facts ok).1

theorem terminal_windows : progressions terminalBoard = [(0,29),(1,28),(5,28)] := by
  decide +kernel

theorem cutoff_at_least_28 {K : Nat}
    (covers : ∀ w, Opposed w → ∃ a d, Window w a d ∧ d ≤ K) : 28 ≤ K := by
  obtain ⟨a,d,on,small⟩ := covers terminalBoard terminal_shape
  have present := mem_progressions.mpr on
  rw [terminal_windows] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at present
  omega

#print axioms fourteen_differences
#print axioms terminal_shape
#print axioms terminal_windows
#print axioms cutoff_at_least_28

end Erdos142Interval90.OpposedDifferences
