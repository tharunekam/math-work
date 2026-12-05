import MatchingOrder
import PerfectSix

/-! A signed cycle of mate pairs lifts to an original cycle when its
sign product is positive. The nine-cycle obstruction then applies to any
nine suitably labeled representatives in a real graph. -/
namespace Ramsey552.MatchingSigns
open EdgePentagons RegularOrders HostDeletion LeaveMatrix PerfectLeave
open MatchingOrder

def shift {V : Type} (mate : V→V) (x : V) (s : Bool) : V := if s then mate x else x

def apart {V : Type} (mate : V→V) (x y : V) : Prop := x≠y ∧ x≠mate y

private theorem different_shifts {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (matchL : IsMatching G mate) {x y : Fin n} (diff : apart mate x y) (a b : Bool) :
    shift mate x a ≠ shift mate y b := by
  cases a <;> cases b <;> simp only [shift,ite_true,ite_false,Bool.false_eq_true]
  · exact diff.1
  · exact diff.2
  · intro eq
    exact diff.2 ((involution matchL x).symm.trans (congrArg mate eq))
  · intro eq
    exact diff.1 ((involution matchL x).symm.trans ((congrArg mate eq).trans (involution matchL y)))

private theorem shifted {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) {x y : Fin n} (a b : Bool)
    (edge : G.adj x (shift mate y b)) :
    G.adj (shift mate x a) (shift mate y (a.xor b)) := by
  have auto (u v : Fin n) (ed : G.adj u v) : G.adj (mate u) (mate v) := by
    have e := commutes reg h u (mate v)
    rw [involution h] at e
    apply Classical.byContradiction
    intro no
    simp [inc,ed,no] at e
  cases a
  · simpa [shift] using edge
  · cases b
    · simpa [shift] using auto x y (by simpa [shift] using edge)
    · simpa [shift,involution h] using auto x (mate y) (by simpa [shift] using edge)

def bit (s : Bool) : Int := if s then 1 else 0

/-- A quotient cycle with distinct opposite classes must lift with odd twist. -/
theorem negative {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) {x y z w : Fin n} (a b c d : Bool)
    (xz : apart mate x z) (yw : apart mate y w)
    (xy : G.adj x (shift mate y a)) (yz : G.adj y (shift mate z b))
    (zw : G.adj z (shift mate w c)) (wx : G.adj w (shift mate x d)) :
    ∃ t : Int,bit a+bit b+bit c+bit d=2*t+1 := by
  have yz' := shifted reg h a b yz
  have zw' := shifted reg h (a.xor b) c zw
  have wx' := shifted reg h ((a.xor b).xor c) d wx
  have xz' := different_shifts h xz false (a.xor b)
  have yw' := different_shifts h yw a ((a.xor b).xor c)
  have twist : (((a.xor b).xor c).xor d)=true := by
    cases v : (((a.xor b).xor c).xor d)
    · rw [v] at wx'
      simp only [shift,ite_false,Bool.false_eq_true] at wx' xz'
      exact (yw' (G.unique xz' xy (G.symm yz') (G.symm wx') zw')).elim
    · rfl
  cases a <;> cases b <;> cases c <;> cases d <;> simp [bit] at twist ⊢ <;>
    first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩


private theorem reverse_edge {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) {x y : Fin n} (s : Bool)
    (ed : G.adj x (shift mate y s)) : G.adj y (shift mate x s) := by
  have sw := shifted reg h s s ed
  cases s <;> simpa [shift] using G.symm sw

def labels : List Nat := [0,1,2,4,5,7,10,13,14]

def links : List (Nat×Nat) := [(0,1),(1,7),(2,7),(0,2),(1,13),(4,13),(0,4),(2,14),(5,14),(0,5),(4,10),(5,10),(1,2),(7,13),(7,14),(4,5),(10,13),(10,14)]

/-- The nine selected labels require only actual unsigned edges between their
mate pairs. The choice of pair orientations and edge signs is internal. -/
theorem no_nine {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (r : Nat→Fin n)
    (dis : ∀i j,i∈labels→j∈labels→i≠j→apart mate (r i) (r j))
    (edges : ∀i j,(i,j)∈links→G.adj (r i) (r j) ∨ G.adj (r i) (mate (r j))) : False := by
  classical
  let s := fun i j=>decide (¬G.adj (r i) (r j))
  have raw (i j : Nat) (mem : (i,j)∈links) : G.adj (r i) (shift mate (r j) (s i j)) := by
    by_cases on : G.adj (r i) (r j)
    · simp [s,shift,on]
    · simpa [s,shift,on] using (edges _ _ mem).resolve_left on
  let sign := fun i j=>s (min i j) (max i j)
  have arc (i j : Nat) (mem : (min i j,max i j)∈links) : G.adj (r i) (shift mate (r j) (sign i j)) := by
    by_cases le : i≤j
    · simp only [Nat.min_eq_left le,Nat.max_eq_right le] at mem
      simpa only [sign,Nat.min_eq_left le,Nat.max_eq_right le] using raw i j mem
    · have ge : j≤i := by omega
      simp only [Nat.min_eq_right ge,Nat.max_eq_left ge] at mem
      simpa only [sign,Nat.min_eq_right ge,Nat.max_eq_left ge] using reverse_edge reg h (s j i) (raw j i mem)
  have cyc (a b c d : Nat) (ok : a∈labels ∧ b∈labels ∧ c∈labels ∧ d∈labels ∧ a≠c ∧ b≠d)
      (es : (min a b,max a b)∈links ∧ (min b c,max b c)∈links ∧
        (min c d,max c d)∈links ∧ (min d a,max d a)∈links) :
      ∃t:Int,bit (sign a b)+bit (sign b c)+bit (sign c d)+bit (sign d a)=2*t+1 := by
    obtain ⟨ha,hb,hc,hd,ac,bd⟩ := ok
    exact negative reg h _ _ _ _ (dis a c ha hc ac) (dis b d hb hd bd)
      (arc _ _ es.1) (arc _ _ es.2.1) (arc _ _ es.2.2.1) (arc _ _ es.2.2.2)
  exact PerfectSix.nine (fun i j=>bit (s i j))
    (cyc 0 1 7 2 (by decide) (by decide))
    (cyc 0 1 13 4 (by decide) (by decide))
    (cyc 0 2 14 5 (by decide) (by decide))
    (cyc 0 4 10 5 (by decide) (by decide))
    (cyc 1 2 7 13 (by decide) (by decide))
    (cyc 1 2 14 7 (by decide) (by decide))
    (cyc 4 5 10 13 (by decide) (by decide))
    (cyc 4 5 14 10 (by decide) (by decide))
    (cyc 7 13 10 14 (by decide) (by decide))

#print axioms no_nine

#print axioms negative
end Ramsey552.MatchingSigns
