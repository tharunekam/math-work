import CheckedLayout

/-! Decode port identities and use the certified branch initialization. -/
namespace W40BitRoute

def little : List Bool → Nat
  | [] => 0
  | h::t => h.toNat + 2*little t

def readTag (keyWidth : Nat) : List Bool → Tag
  | [] => ⟨0,false,0⟩
  | b::tail => ⟨little (tail.take keyWidth),b,little (tail.drop keyWidth)⟩

theorem pad_valid (v : Nat → Bool) (lane keyWidth : Nat) (labels : List Nat) (ps : List Nat)
    (ok : ps.all (fun i =>
      let t := readTag keyWidth (signature labels i)
      (t.key == 0) && (t.sign == false)) = true) :
    Valid (At (fun bits => meaning v lane (readTag keyWidth bits)) labels) (positions id ps) := by
  intro i h
  obtain ⟨j,hj,rfl⟩ := positions_has _ _ i h
  obtain ⟨k,s⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ hj)
  apply Or.inr
  simp only [id_eq,eq_of_beq k,eq_of_beq s,atomValue,if_true]

theorem canonical_seed {k : Circuit} {ps : List Nat} (l : Layout k ps)
    (v : Nat → Bool) (lane keyWidth base : Nat) (facts : List (List Bool))
    (known : ∀ t ∈ facts.map (readTag keyWidth), meaning v lane t) :
    Valid (At (fun a => meaning v lane (readTag keyWidth a)) (moved (route k) ps))
      (forward k.ascending (swapSigns (initialFacts base ps facts) k.negative)) :=
  from_ports l (initial_valid _ _ _ _ (fun _ ht => known _ (List.mem_map_of_mem ht)))

end W40BitRoute
#print axioms W40BitRoute.canonical_seed
