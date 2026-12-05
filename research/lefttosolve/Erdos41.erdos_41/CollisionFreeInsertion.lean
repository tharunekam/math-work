module

prelude
public import PrefixTransplant

@[expose] public section

namespace Erdos41.CollisionFreeInsertion

open PrefixTransplant

/-- Compare triples after cancelling all common copies of the proposed element.
An old element can be used to pad a shorter equality back to three terms. -/
def Separated (P : Nat → Prop) (x : Nat) : Prop :=
  ∀ (k : Nat) (u v : List Nat), 0<k → k+u.length=3 → v.length=3 →
    Supported P u → Supported P v → k*x+u.sum≠v.sum

private theorem append_supported {P : Nat → Prop} {a b : List Nat}
    (ha : Supported P a) (hb : Supported P b) : Supported P (a++b) := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact ha _ h
  · exact hb _ h

private theorem copies_supported {P : Nat → Prop} {s : Nat} (hs : P s) (n : Nat) :
    Supported P (List.replicate n s) := by
  intro z hz
  simpa [List.eq_of_mem_replicate hz] using hs

private theorem short_perm {P : Nat → Prop} {s : Nat} (hp : B3 P) (hs : P s)
    (u v : List Nat) (hu : Supported P u) (hv : Supported P v)
    (hl : u.length=v.length) (hb : u.length≤3) (he : u.sum=v.sum) : u.Perm v := by
  let extra := List.replicate (3-u.length) s
  apply (List.perm_append_left_iff extra).mp
  apply hp _ _ (append_supported (copies_supported hs _) hu) (append_supported (copies_supported hs _) hv)
  · simp only [List.length_append,List.length_replicate]; omega
  · simp only [List.length_append,List.length_replicate]; omega
  · simp [he]

private theorem split {P : Nat → Prop} (x : Nat) (l : List Nat)
    (h : Supported (fun a => a=x ∨ P a) l) :
    ∃ k t, Supported P t ∧ l.Perm (List.replicate k x ++ t) := by
  induction l with
  | nil => exact ⟨0,[],by simp [Supported],.refl _⟩
  | cons a l ih =>
    obtain ⟨k,t,ht,perm⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a (by simp) with hax | ha
    · subst a
      exact ⟨k+1,t,ht,by simpa [List.replicate_succ] using perm.cons x⟩
    · refine ⟨k,a::t,?_,List.perm_cons_append_cons a perm⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact ht b hb

private theorem impossible {P : Nat → Prop} {x s : Nat} (hs : P s) (sep : Separated P x)
    (k j : Nat) (u v : List Nat) (hu : Supported P u) (hv : Supported P v)
    (hk : k+u.length=3) (hj : j+v.length=3) (eqs : k*x+u.sum=j*x+v.sum)
    (lt : j<k) : False := by
  let pad := List.replicate j s
  have hm : (k-j)*x+j*x=k*x := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : j≤k)]
  apply sep (k-j) (pad++u) (pad++v) (by omega) _ _
      (append_supported (copies_supported hs _) hu) (append_supported (copies_supported hs _) hv)
  · simp only [List.sum_append]; omega
  · simp only [pad,List.length_append,List.length_replicate]; omega
  · simp only [pad,List.length_append,List.length_replicate]; omega

/-- Ordered triples stay unique when the old triples are unique and every
uncancelled collision with one, two, or three new copies has been excluded. -/
theorem b3_insert {P : Nat → Prop} {s x : Nat} (hp : B3 P) (hs : P s) (sep : Separated P x) :
    B3 (fun a => a=x ∨ P a) := by
  intro a b ha hb la lb eqs
  obtain ⟨k,u,hu,pu⟩ := split x a ha
  obtain ⟨j,v,hv,pv⟩ := split x b hb
  have hk := pu.length_eq
  have hj := pv.length_eq
  simp only [List.length_append,List.length_replicate,la,lb] at hk hj
  have eq := pu.sum_nat.symm.trans (eqs.trans pv.sum_nat)
  simp only [List.sum_append,List.sum_replicate_nat] at eq
  have same : k=j := by
    by_cases h : j<k
    · exact False.elim (impossible hs sep k j u v hu hv hk.symm hj.symm eq h)
    by_cases h' : k<j
    · exact False.elim (impossible hs sep j k v u hv hu hj.symm hk.symm eq.symm h')
    omega
  subst j
  have perm := short_perm hp hs u v hu hv (by omega) (by omega) (by omega)
  exact pu.trans ((perm.append_left _).trans pv.symm)

end Erdos41.CollisionFreeInsertion
#print axioms Erdos41.CollisionFreeInsertion.b3_insert
