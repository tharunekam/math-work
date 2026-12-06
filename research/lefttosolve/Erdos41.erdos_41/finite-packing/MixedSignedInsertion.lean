import MixedSignedRow
import CollisionFreeInsertion

namespace Erdos41.MixedSignedInsertion

open PrefixTransplant

/-- A clear bit excludes an uncancelled equality with precisely k copies of x. -/
def clear (row : List Nat) (M x k : Nat) : Prop :=
  (MixedSignedRow.table id (fun a => M-a) row 3 (3-k)).testBit ((3-k)*M+k*x)=false

theorem clear_iff (row : List Nat) (M x k : Nat) (bound : ∀ a∈row, a≤M) :
    clear row M x k ↔ ¬ ∃ l r : List Nat, l.length=3 ∧ r.length=3-k ∧
      (∀ a∈l, a∈row) ∧ (∀ a∈r, a∈row) ∧ l.sum=k*x+r.sum := by
  let b := (MixedSignedRow.table id (fun a => M-a) row 3 (3-k)).testBit ((3-k)*M+k*x)
  have neg : b=false ↔ ¬ b=true := by cases b <;> decide
  exact neg.trans (not_congr (MixedSignedRow.signed_iff row M 3 (3-k) (k*x) bound))

theorem separated_iff (row : List Nat) (M x : Nat) (bound : ∀ a∈row, a≤M) :
    CollisionFreeInsertion.Separated (fun a => a∈row) x ↔
      ∀ k, 0<k → k≤3 → clear row M x k := by
  constructor
  · intro sep k hk h3
    apply (clear_iff row M x k bound).mpr
    rintro ⟨l,r,hl,hr,sl,sr,eq⟩
    exact sep k r l hk (by omega) hl sr sl eq.symm
  · intro free k u v hk hu hv su sv eq
    have h3 : k≤3 := by omega
    exact (clear_iff row M x k bound).mp (free k hk h3)
      ⟨v,u,hv,by omega,sv,su,eq.symm⟩

private theorem separated_of_new (row : List Nat) (x : Nat) (fresh : x∉row)
    (h : B3 (fun a => a∈x::row)) : CollisionFreeInsertion.Separated (fun a => a∈row) x := by
  intro k u v hk hu hv su sv eq
  have copies : x ∈ List.replicate k x := by
    cases k with
    | zero => omega
    | succ n => simp [List.replicate_succ]
  have left : Supported (fun a => a∈x::row) (List.replicate k x ++ u) := by
    intro a ha
    rcases List.mem_append.mp ha with inCopies | inOld
    · exact List.mem_cons.mpr (Or.inl (List.eq_of_mem_replicate inCopies))
    · exact List.mem_cons_of_mem _ (su a inOld)
  have right : Supported (fun a => a∈x::row) v :=
    fun a ha => List.mem_cons_of_mem _ (sv a ha)
  have perm := h _ _ left right (by simpa only [List.length_append,List.length_replicate] using hu)
    hv (by simpa only [List.sum_append,List.sum_replicate_nat] using eq)
  exact fresh (sv x (perm.subset (List.mem_append.mpr (Or.inl copies))))

/-- The three lookups of the incremental signed ledger decide an arbitrary fresh insertion. -/
theorem insert_iff (row : List Nat) (M x s : Nat) (bound : ∀ a∈row, a≤M)
    (hs : s∈row) (hp : B3 (fun a => a∈row)) (fresh : x∉row) :
    B3 (fun a => a∈x::row) ↔ clear row M x 1 ∧ clear row M x 2 ∧ clear row M x 3 := by
  constructor
  · intro h
    have free := (separated_iff row M x bound).mp (separated_of_new row x fresh h)
    exact ⟨free 1 (by decide) (by decide),free 2 (by decide) (by decide),
      free 3 (by decide) (by decide)⟩
  · rintro ⟨one,two,three⟩
    have sep := (separated_iff row M x bound).mpr (by
      intro k hk h3
      rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl | rfl | rfl
      · exact one
      · exact two
      · exact three)
    simpa only [List.mem_cons] using CollisionFreeInsertion.b3_insert hp hs sep

/-- Appending a strictly larger integer needs only the one- and two-copy lookups. -/
theorem append_iff (row : List Nat) (M x s : Nat) (bound : ∀ a∈row, a≤M)
    (hs : s∈row) (hp : B3 (fun a => a∈row)) (above : ∀ a∈row, a<x) :
    B3 (fun a => a∈x::row) ↔ clear row M x 1 ∧ clear row M x 2 := by
  have fresh : x∉row := fun hx => Nat.lt_irrefl _ (above x hx)
  have third : clear row M x 3 := by
    apply (clear_iff row M x 3 bound).mpr
    rintro ⟨l,r,hl,hr,sl,_,eq⟩
    obtain ⟨a,b,c,rfl⟩ : ∃ a b c, l=[a,b,c] :=
      ⟨_,_,_,List.eq_getElem_of_length_eq_three l hl⟩
    have ha := above a (sl a (by simp))
    have hb := above b (sl b (by simp))
    have hc := above c (sl c (by simp))
    have empty : r=[] := List.length_eq_zero_iff.mp (by omega)
    subst r
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
    omega
  rw [insert_iff row M x s bound hs hp fresh]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,third⟩⟩

#print axioms Erdos41.MixedSignedInsertion.insert_iff
#print axioms Erdos41.MixedSignedInsertion.append_iff

end Erdos41.MixedSignedInsertion
