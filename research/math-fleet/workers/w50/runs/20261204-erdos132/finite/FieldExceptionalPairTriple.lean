import FieldExceptionalThreeSpokes
import FieldExceptionalNineBudget

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.PlanarGram (Plane)
open Signature Leaves

def pair (w a b : Nat) (l : Fin 5) : Diagram := ⟨6,w,[a,b],l.val⟩

def triple (w a b c : Nat) (u v z : Fin 5) : Diagram :=
  ⟨6,w,[a,b,c],u.val+8*v.val+64*z.val⟩

private theorem base_slot (w : Nat) (stars : List Nat) (l : Nat)
    (i j : Fin 6) (lt : i<j) :
    (Diagram.mk 6 w stars l).edge i.val j.val=old w i j := by
  have h : i.val≤j.val := lt.le
  simp only [Diagram.edge,smallEdge,Leaves.digit,slot,old,
    min_eq_left h,max_eq_right h,j.isLt,if_true] <;> rfl

private theorem two_spoke (w a b : Nat) (l : Fin 5) (i : Fin 6) (j : Fin 2) :
    (pair w a b l).edge i.val (6+j.val)=Leaves.digit 3 (![a,b] j) i.val := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem three_spoke (w a b c : Nat) (u v z : Fin 5) (i : Fin 6) (j : Fin 3) :
    (triple w a b c u v z).edge i.val (6+j.val)=Leaves.digit 3 (![a,b,c] j) i.val := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem three_digits : ∀ u v z : Fin 5,
    Leaves.digit 3 (u.val+8*v.val+64*z.val) 0=u.val ∧
    Leaves.digit 3 (u.val+8*v.val+64*z.val) 1=v.val ∧
    Leaves.digit 3 (u.val+8*v.val+64*z.val) 2=z.val := by decide +kernel

/-- A two-singleton row is read on the actual six-plus-two subset. -/
theorem physical_pair {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : ElevenCoreContext A 6 x R) {w a b : Nat} {p q : Plane}
    (pin : p∈A) (qin : q∈A) (pout : p∉physicalCore 6 x) (qout : q∉physicalCore 6 x)
    (ne : p≠q) (pa : Star (n:=6) x R p a) (qb : Star (n:=6) x R q b)
    (base : ∀ i j : Fin 6,i≠j → dist (x i.val) (x j.val)=R (old w i j))
    (l : Fin 5) (edge : dist p q=R l.val) :
    ∃ f : Fin (pair w a b l).size ↪ Plane,(∀ i,f i∈A) ∧ Actual (pair w a b l) f R := by
  classical
  let sites : Fin 2 ↪ Plane := ⟨![p,q],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all⟩
  obtain ⟨f,mem,good,_⟩ := append_actual ctx (pair w a b l) rfl rfl sites
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
    (by intro i j lt; rw [base_slot]; exact base i j lt.ne) (by
      intro i j
      rw [two_spoke]
      fin_cases j
      · exact (dist_comm _ _).trans (pa i)
      · exact (dist_comm _ _).trans (qb i)) (by
      intro i j lt
      fin_cases i <;> fin_cases j <;> try omega
      change dist p q=R (Leaves.digit 3 l.val 0)
      have h : Leaves.digit 3 l.val 0=l.val := by fin_cases l <;> rfl
      rw [h]
      exact edge)
  exact ⟨f,mem,good⟩

/-- The three numerical links are exactly the three pair distances among
the actual marked exterior sites. -/
theorem physical_triple {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : ElevenCoreContext A 6 x R) {w a b c : Nat} {p q r : Plane}
    (pin : p∈A) (qin : q∈A) (rin : r∈A)
    (pout : p∉physicalCore 6 x) (qout : q∉physicalCore 6 x) (rout : r∉physicalCore 6 x)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (pa : Star (n:=6) x R p a) (qb : Star (n:=6) x R q b) (rc : Star (n:=6) x R r c)
    (base : ∀ i j : Fin 6,i≠j → dist (x i.val) (x j.val)=R (old w i j))
    (u v z : Fin 5) (epq : dist p q=R u.val) (epr : dist p r=R v.val) (eqr : dist q r=R z.val) :
    ∃ f : Fin (triple w a b c u v z).size ↪ Plane,(∀ i,f i∈A) ∧
      Actual (triple w a b c u v z) f R ∧ ∀ i : Fin 6,∃ j,f j=x i.val := by
  classical
  let sites : Fin 3 ↪ Plane := ⟨![p,q,r],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all⟩
  apply append_actual ctx _ rfl rfl sites
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption
  · intro i j lt
    rw [base_slot]
    exact base i j lt.ne
  · intro i j
    rw [three_spoke]
    fin_cases j
    · exact (dist_comm _ _).trans (pa i)
    · exact (dist_comm _ _).trans (qb i)
    · exact (dist_comm _ _).trans (rc i)
  · intro i j lt
    obtain ⟨hu,hv,hz⟩ := three_digits u v z
    fin_cases i <;> fin_cases j <;> try omega
    · exact hu.symm ▸ epq
    · exact hv.symm ▸ epr
    · exact hz.symm ▸ eqr

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.physical_pair
#print axioms Erdos132.FieldTables.Exceptional.physical_triple
