import APJoined
import OriginalBridge
import HistoricalCover

namespace GreenHitting.F6Prefix18
open Green17Bridge Green17Bridge.Historical
set_option maxRecDepth 300000
set_option maxHeartbeats 0

def sourceGuard : List (Literal Nat) := [(262,false),(263,false),(264,false),(265,false),(266,false),(268,false),(269,false),(271,false),(275,true),(258,false),(259,true),(246,false),(244,true),(228,false),(237,true),(206,false),(201,true),(218,true)]

theorem signedOriginal : ExcludesCube counterexampleCNF sourceGuard := by
  intro f hf hm
  have redIn : seed.all (fun x => decide (x < 278) && sourceGuard.contains (x,true)) = true := by decide +kernel
  have blueIn : blueSeed.all (fun x => decide (x < 278) && sourceGuard.contains (x,false)) = true := by decide +kernel
  have hr : ∀ x ∈ seed, extend f x = true := by
    intro x hx
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp redIn x hx)
    have hlt : x < 278 := of_decide_eq_true h.1
    have hmem : (x,true) ∈ sourceGuard := by simpa using h.2
    have hval : f x = true := hm (x,true) hmem
    simpa only [extend, if_pos hlt] using hval
  obtain ⟨x,hx,hval⟩ := signedNumerical (noTriple_of_cnf hf) (edges_of_cnf hf) (initial_of_cnf hf) hr
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp blueIn x hx)
  have hlt : x < 278 := of_decide_eq_true h.1
  have hmem : (x,false) ∈ sourceGuard := by simpa using h.2
  have hblue : f x = false := hm (x,false) hmem
  have hred : f x = true := by simpa only [extend, if_pos hlt] using hval
  exact Bool.noConfusion (hblue.symm.trans hred)

private theorem transfer (c : List (Literal Nat))
    (cover : sourceGuard.all (fun l => c.contains l) = true) : ExcludesCube counterexampleCNF c := by
  intro f hf hm
  apply signedOriginal f hf
  intro l hl
  exact hm l (by simpa using List.all_eq_true.mp cover l hl)

private theorem allCovered : (List.range 46).all (fun i =>
    sourceGuard.all (fun l => ((historicalTree.guards [])[1997+i]!).contains l)) = true := by decide +kernel

theorem allFortySix (i : Fin 46) : ExcludesCube counterexampleCNF ((historicalTree.guards [])[1997+i.val]!) :=
  transfer _ (List.all_eq_true.mp allCovered i.val (List.mem_range.mpr i.isLt))

end GreenHitting.F6Prefix18
#print axioms GreenHitting.F6Prefix18.signedOriginal
#print axioms GreenHitting.F6Prefix18.allFortySix
