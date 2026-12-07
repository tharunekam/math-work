import OpposedFourteen

namespace Erdos142Interval90.OpposedDifferences

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private def traceBoards : List Sample := [
  ⟨1037990836568793236066642103,[5]⟩,
  ⟨898369097785535680315459303,[12]⟩,
  ⟨1055298868892630324751743159,[19]⟩,
  ⟨1037990836604026807030766135,[20]⟩,
  ⟨573310772451936597246910903,[22]⟩,
  ⟨1146612644380029238596712631,[23]⟩,
  ⟨1147488597582887149472198094,[24]⟩,
  ⟨1146574865448166281435003063,[25]⟩,
  ⟨1037793917615096622908096925,[6,15]⟩,
  ⟨1000111075098567531428952247,[11,16]⟩,
  ⟨885924659107591675207342647,[4,17]⟩,
  ⟨1142101678075293747255038317,[8,21]⟩,
  ⟨1146621549513282446754343387,[13,26]⟩,
  ⟨1148609567893497645766838503,[10,27]⟩,
  ⟨840310159701499260038656237,[15,28]⟩,
  ⟨1143235712776443064421845911,[7,29]⟩,
  ⟨1142101678005243045536118967,[4,7,9]⟩,
  ⟨1146619949307740791073558893,[3,10,14]⟩,
  ⟨1055303062045603847851365223,[1,17,18]⟩,
  ⟨1059510925075268037772425399,[1,9,21]⟩,
  ⟨1061546445610215437607162039,[2,3,27]⟩,
  ⟨1149720952068295391564678971,[9,17,28]⟩,
  ⟨1064375234376582937786562743,[6,18,28]⟩,
  ⟨1147488570738442580044929591,[4,8,29]⟩]

private theorem trace_physical : traceBoards.all checked = true := by decide +kernel
private theorem insufficient : possible 17 (traceBoards.map Sample.steps) = false := by decide +kernel

theorem trace_difference_lower {D : List Nat}
    (covers : ∀ w, Opposed w → ∃ a d, Window w a d ∧ d ∈ D) :
    18 ≤ D.eraseDups.length := by
  by_contra few
  have reaches := possible_of_meets (D := D.eraseDups)
    (menus := traceBoards.map Sample.steps) 17 (by omega) (by
      intro m member
      obtain ⟨r,sampled,eq⟩ := List.mem_map.mp member
      subst m
      have physical := facts (List.all_eq_true.mp trace_physical r sampled)
      obtain ⟨a,d,on,paid⟩ := covers r.word physical.1
      exact ⟨d,physical.2 a d on,List.mem_eraseDups.mpr paid⟩)
  exact Bool.noConfusion (insufficient.symm.trans reaches)

#print axioms trace_difference_lower

end Erdos142Interval90.OpposedDifferences
