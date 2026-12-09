import EightWitness00
import EightWitness01
import EightWitness02
import EightWitness03
import EightWitness04
import EightWitness05
import EightWitness06
import EightWitness07
import EightWitness08
import EightWitness09
import EightWitness10
import EightWitness11
import EightWitness12
import EightWitness13
import EightWitness14
import EightWitness15

namespace Erdos19.EightSearch

def allBundles : List Bundle := Part00.data ++ Part01.data ++ Part02.data ++ Part03.data ++ Part04.data ++ Part05.data ++ Part06.data ++ Part07.data ++ Part08.data ++ Part09.data ++ Part10.data ++ Part11.data ++ Part12.data ++ Part13.data ++ Part14.data ++ Part15.data

set_option maxRecDepth 10000 in
theorem bundles_checked : allBundles.all Bundle.good=true := by
  simp only [allBundles,List.all_append,Part00.checked,Part01.checked,Part02.checked,Part03.checked,Part04.checked,Part05.checked,Part06.checked,Part07.checked,Part08.checked,Part09.checked,Part10.checked,Part11.checked,Part12.checked,Part13.checked,Part14.checked,Part15.checked,Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_viable_bases : allBundles.map Bundle.key=viableBases := by decide +kernel

/-- Every form reached from any one of the 907 viable marked six-line bases
is isomorphic to a named original thirteen-point, eight-line model. -/
theorem every_eighth_form_classified (core counts : List Nat) (viable : (core,counts)∈viableBases)
    (form : List Nat) (visited : form∈eightForms core counts) :
    ∃ idx masks order, catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm form := by
  rw [←all_viable_bases] at viable
  obtain ⟨b,member,keys⟩:=List.mem_map.mp viable
  have first := congrArg Prod.fst keys
  have second := congrArg Prod.snd keys
  change b.core=core at first
  change b.counts=counts at second
  rw [←first,←second] at visited
  exact represented_in_checked_bundle b (List.all_eq_true.mp bundles_checked _ member) form visited

#print axioms every_eighth_form_classified
end Erdos19.EightSearch
