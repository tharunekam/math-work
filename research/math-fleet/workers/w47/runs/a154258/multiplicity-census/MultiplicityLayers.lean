module
prelude
public import ShiftBits
public import Init.Data.Vector.OfFn
public import Init.Data.Vector.Lemmas
public import Init.Data.List.Sublist
public import Init.Data.List.Pairwise
import Init.ByCases
import Init.RCases
import Init.Omega

@[expose] public section
namespace A154258.Bits.Multiplicity

def layers (P cap K : Nat) : List Nat → Vector Nat (K+1)
  | [] => Vector.ofFn fun i => if i.val=0 then cap else 0
  | u::us =>
    let prev := layers P cap K us
    Vector.ofFn fun i => if i.val=0 then cap else
      prev[i.val] ||| ((P <<< u) &&& prev[i.val-1]'(by omega))

def selection (P n : Nat) (us : List Nat) (k : Nat) :=
  ∃ chosen : List Nat, chosen.Sublist us ∧ chosen.length=k ∧
    ∀ u ∈ chosen, u≤n ∧ P.testBit (n-u) = true

theorem layers_sound {P cap K n : Nat} (us : List Nat) (i : Fin (K+1))
    (h : ((layers P cap K us)[i.val]).testBit n = true) : selection P n us i.val := by
  induction us generalizing i with
  | nil =>
    by_cases hi : i.val=0
    · exact ⟨[],.slnil,hi.symm,by simp⟩
    · simp [layers,hi] at h
  | cons u us ih =>
    by_cases hi : i.val=0
    · exact ⟨[],List.nil_sublist _,hi.symm,by simp⟩
    · simp only [layers,Vector.getElem_ofFn,hi,if_false,Nat.testBit_or,
        Nat.testBit_and,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with old | ⟨⟨hun,hprime⟩,rest⟩
      · obtain ⟨chosen,sub,len,each⟩ := ih i old
        exact ⟨chosen,sub.cons u,len,each⟩
      · let j : Fin (K+1) := ⟨i.val-1,by omega⟩
        obtain ⟨chosen,sub,len,each⟩ := ih j rest
        refine ⟨u::chosen,sub.cons_cons u,?_,?_⟩
        · rw [List.length_cons,len]
          dsimp [j]
          omega
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | tail
          · exact ⟨hun,hprime⟩
          · exact each _ tail

theorem distinct_selection {P cap K n : Nat} {us : List Nat} (hu : us.Nodup)
    (i : Fin (K+1)) (h : ((layers P cap K us)[i.val]).testBit n=true) :
    ∃ chosen : List Nat, chosen.Nodup ∧ chosen.length=i.val ∧
      ∀ u ∈ chosen, u ∈ us ∧ u≤n ∧ P.testBit (n-u)=true := by
  obtain ⟨c,sub,len,each⟩ := layers_sound us i h
  exact ⟨c,List.Nodup.sublist sub hu,len,fun u h => ⟨sub.subset h,each u h⟩⟩

end A154258.Bits.Multiplicity
#print axioms A154258.Bits.Multiplicity.distinct_selection
