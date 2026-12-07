module
prelude
public import CanonicalFutureWitness
public import CanonicalCubicSlack

@[expose] public section
namespace Erdos41.CanonicalDisjointObstructions
open PrefixTransplant CanonicalFutureWitness

def Separate (e f : List Nat) : Prop := ∀ j∈e,j∉f

theorem prefix_separated (a : Nat → Nat) (i x : Nat) (before : ∀j,j<i → a j<x)
    (safe : B3 (fun z => z=x ∨ ∃j,j<i ∧ a j=z)) :
    CollisionFreeInsertion.Separated (fun z => ∃j,j<i ∧ a j=z) x := by
  intro k u v hk hu hv su sv sum
  have copies : x∈List.replicate k x := by
    cases k with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  have left : Supported (fun z => z=x ∨ ∃j,j<i ∧ a j=z) (List.replicate k x++u) := by
    intro z hz
    rcases List.mem_append.mp hz with rep|old
    · exact Or.inl (List.eq_of_mem_replicate rep)
    · exact Or.inr (su z old)
  have perm := safe _ _ left (fun z hz => Or.inr (sv z hz))
    (by simpa only [List.length_append,List.length_replicate] using hu) hv
    (by simpa only [List.sum_append,List.sum_replicate_nat] using sum)
  obtain ⟨j,early,eq⟩ := sv x (perm.subset (List.mem_append.mpr (Or.inl copies)))
  have l := before j early
  omega

theorem pack (W : List Nat → Prop) (i T n : Nat)
    (available : ∀ f : List Nat, f.length≤T → (∀j∈f,i≤j) →
      ∃ e : List Nat,W e ∧ e≠[] ∧ e.length≤5 ∧ (∀j∈e,i≤j) ∧ Separate e f)
    (quota : ∀ k,k<n → 5*k≤T) :
    ∃ es : List (List Nat), es.length=n ∧ es.flatten.length≤5*n ∧
      (∀ e∈es,W e ∧ e≠[] ∧ ∀j∈e,i≤j) ∧ es.Pairwise Separate := by
  induction n with
  | zero => exact ⟨[],rfl,by decide,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨es,card,volume,good,dis⟩ := ih (fun j hj => quota j (by omega))
    have bounded := Nat.le_trans volume (quota k (by omega))
    have early : ∀j∈es.flatten,i≤j := by
      intro j hj
      obtain ⟨e,he,jm⟩ := List.mem_flatten.mp hj
      exact (good e he).2.2 j jm
    obtain ⟨e,we,ne,size,after,avoids⟩ := available es.flatten bounded early
    refine ⟨e::es,by simp only [List.length_cons,card],?_,?_,?_⟩
    · simp only [List.flatten_cons,List.length_append]
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|member
      · exact ⟨we,ne,after⟩
      · exact good q member
    · apply List.pairwise_cons.mpr
      refine ⟨?_,dis⟩
      intro q hq j je jq
      exact avoids j je (List.mem_flatten.mpr ⟨q,hq,jq⟩)

/-- Every locally admissible hole in the canonical cubic sequence has n
obstructions with pairwise disjoint nonempty future portions whenever the
rational rank slack pays for five times each prior number of witnesses. -/
theorem matched (D U V L Q T n : Nat) (s : FrontierCanonicalPath.Node (fun j => D*j^3))
    (empty : s.row=[]) (i x : Nat) (above : ∀j,j<i → FrontierCanonicalPath.seq s j<x)
    (gap : x<FrontierCanonicalPath.seq s i)
    (safe : B3 (fun z => z=x ∨ ∃j,j<i ∧ FrontierCanonicalPath.seq s j=z))
    (vp : 0<V) (qp : 0<Q) (slope : Q≤L) (factor : U*L^3≤D*V*Q^3)
    (margin : Q*(s.depth+i+1+T)≤L*(s.depth+i+2))
    (price : ∀j,V*FrontierCanonicalPath.seq s (i+j)≤U*(s.depth+i+j+1)^3)
    (quota : ∀k,k<n → 5*k≤T) :
    ∃ es : List (List Nat),es.length=n ∧ es.flatten.length≤5*n ∧
      (∀e∈es,Witness (FrontierCanonicalPath.seq s) i x e ∧ e≠[] ∧ ∀j∈e,i≤j) ∧
      es.Pairwise Separate := by
  apply pack _ i T n _ quota
  intro f size later
  have small : s.depth+i+1+f.length≤s.depth+i+1+T := by omega
  have slack := Nat.le_trans (Nat.mul_le_mul_left Q small) margin
  have blocked := CanonicalCubicSlack.resilient D U V L Q s empty i x above gap f later
    vp qp slope factor slack price
  exact after_deletion _ i x f (FrontierCanonicalPath.infinite s).2.2 blocked
    (prefix_separated _ i x above safe)

end Erdos41.CanonicalDisjointObstructions
#print axioms Erdos41.CanonicalDisjointObstructions.prefix_separated
#print axioms Erdos41.CanonicalDisjointObstructions.pack
#print axioms Erdos41.CanonicalDisjointObstructions.matched
