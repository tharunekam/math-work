import Init
import Init.ByCases
import Init.Data.List.Nat.Sum
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega

namespace Erdos41.MixedSignedLedger

/-- Position w in the (p,q) coefficient of a two-variable membership ledger.
For signed sums, take f(z)=z and g(z)=M-z with all row entries at most M. -/
def Represented (f g : Nat → Nat) (A : Nat → Prop) (p q w : Nat) : Prop :=
  ∃ l r : List Nat, l.length = p ∧ r.length = q ∧
    (∀ z ∈ l, A z) ∧ (∀ z ∈ r, A z) ∧ w = (l.map f).sum + (r.map g).sum

theorem remove_one (f : Nat → Nat) {x : Nat} {l : List Nat} (hx : x ∈ l) :
    ∃ u : List Nat, l.length = u.length + 1 ∧
      (l.map f).sum = (u.map f).sum + f x ∧ (∀ z ∈ u, z ∈ l) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
  refine ⟨a ++ b, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons]
    omega
  · simp only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons]
    omega
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))

theorem mono {f g : Nat → Nat} {A B : Nat → Prop} {p q w : Nat}
    (h : ∀ z, A z → B z) (old : Represented f g A p q w) :
    Represented f g B p q w := by
  rcases old with ⟨l,r,lp,rq,hl,hr,hw⟩
  exact ⟨l,r,lp,rq,fun z hz => h z (hl z hz), fun z hz => h z (hr z hz),hw⟩

/-- The exact incremental recurrence used by the 12 masks p≤3,q≤2. -/
theorem insert_iff (f g : Nat → Nat) (A : Nat → Prop) (x p q w : Nat) :
    Represented f g (fun z => A z ∨ z=x) p q w ↔
      Represented f g A p q w ∨
      (∃ i t, p=i+1 ∧ w=t+f x ∧ Represented f g (fun z => A z ∨ z=x) i q t) ∨
      (∃ j t, q=j+1 ∧ w=t+g x ∧ Represented f g (fun z => A z ∨ z=x) p j t) := by
  constructor
  · rintro ⟨l,r,lp,rq,hl,hr,hw⟩
    by_cases hx : x ∈ l
    · obtain ⟨u,lu,su,hu⟩ := remove_one f hx
      right; left
      refine ⟨u.length,(u.map f).sum+(r.map g).sum,by omega,by omega,?_⟩
      exact ⟨u,r,rfl,rq,fun z hz => hl z (hu z hz),hr,rfl⟩
    · by_cases hy : x ∈ r
      · obtain ⟨v,rv,sv,hv⟩ := remove_one g hy
        right; right
        refine ⟨v.length,(l.map f).sum+(v.map g).sum,by omega,by omega,?_⟩
        exact ⟨l,v,lp,rfl,hl,fun z hz => hr z (hv z hz),rfl⟩
      · left
        refine ⟨l,r,lp,rq,?_,?_,hw⟩
        · intro z hz
          exact (hl z hz).resolve_right (fun e => hx (e ▸ hz))
        · intro z hz
          exact (hr z hz).resolve_right (fun e => hy (e ▸ hz))
  · rintro (old | ⟨i,t,hp,hw,next⟩ | ⟨j,t,hq,hw,next⟩)
    · exact mono (fun _ h => Or.inl h) old
    · rcases next with ⟨l,r,lp,rq,hl,hr,ht⟩
      refine ⟨x::l,r,by simp [lp,hp],rq,?_,hr,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with e | h
        · exact Or.inr e
        · exact hl z h
      · simp only [List.map_cons,List.sum_cons]
        omega
    · rcases next with ⟨l,r,lp,rq,hl,hr,ht⟩
      refine ⟨l,x::r,lp,by simp [rq,hq],hl,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with e | h
        · exact Or.inr e
        · exact hr z h
      · simp only [List.map_cons,List.sum_cons]
        omega

#print axioms Erdos41.MixedSignedLedger.insert_iff

end Erdos41.MixedSignedLedger
