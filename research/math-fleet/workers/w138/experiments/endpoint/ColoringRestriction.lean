import LeftInsertion

namespace W40Coloring

abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool

def Packet (h : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

def Outcome (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
end W40Coloring

namespace Erdos107Endpoint

def oldPart (g : W40Coloring.Coloring) : Old := fun a b c => g a.succ b.succ c.succ

def leastSigns (g : W40Coloring.Coloring) : Pair → Bool := fun x => g 0 x.1.succ x.2.succ

private theorem pos (a : Vertex) : (0 : Fin 16) < a.succ := Nat.zero_lt_succ a.val

private theorem up {a b : Vertex} (h : a < b) : a.succ < b.succ := Nat.succ_lt_succ h

theorem leftAllowed_of_avoider (g : W40Coloring.Coloring) (hp : W40Coloring.Packet g)
    (hn : ¬ W40Coloring.Outcome g) : LeftAllowed (oldPart g) (leastSigns g) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b c ab bc
    exact hp 0 a.succ b.succ c.succ (pos a) (up ab) (up bc)
  · rintro ⟨a,b⟩ ⟨c,d,ab,bc,cd,h₁,h₂⟩
    change g 0 a.succ b.succ = false
    cases e : g 0 a.succ b.succ with
    | false => rfl
    | true => exact False.elim (hn (Or.inl ⟨0,a.succ,b.succ,c.succ,d.succ,
        pos a,up ab,up bc,up cd,e,h₁,h₂⟩))
  · rintro ⟨a,b⟩ ⟨c,d,e,ab,bc,cd,de,h₁,h₂,h₃⟩
    change g 0 a.succ b.succ = true
    cases bit : g 0 a.succ b.succ with
    | false => exact False.elim (hn (Or.inr (Or.inl ⟨0,a.succ,b.succ,c.succ,d.succ,e.succ,
        pos a,up ab,up bc,up cd,up de,bit,h₁,h₂,h₃⟩)))
    | true => rfl
  · rintro ⟨i,j⟩ ⟨p,q⟩ arms ⟨hpos,hneg⟩
    rcases arms with ⟨b,⟨ij,jb,ht⟩,⟨pq,qb,hf⟩⟩ | ⟨ib,r, pq,qr,rj,hf,hg⟩
    · exact hn (Or.inr (Or.inr (Or.inl ⟨0,b.succ,i.succ,j.succ,p.succ,q.succ,
        pos i,up ij,up jb,pos p,up pq,up qb,hpos,ht,hneg,hf⟩)))
    · exact hn (Or.inr (Or.inr (Or.inr ⟨0,j.succ,i.succ,p.succ,q.succ,r.succ,
        pos i,up ib,pos p,up pq,up qr,up rj,hpos,hneg,hf,hg⟩)))

theorem outcome_of_left_conflict (g : W40Coloring.Coloring) (hp : W40Coloring.Packet g)
    (x : Pair) (neg : TrueFour (oldPart g) x)
    (path : Reach (FalseFive (oldPart g)) (LeftEdge (oldPart g)) x) :
    W40Coloring.Outcome g := by
  apply Classical.byContradiction
  intro avoid
  exact ((left_extension_iff_no_conflict (oldPart g)).mp
    ⟨leastSigns g,leftAllowed_of_avoider g hp avoid⟩) x neg path

#print axioms leftAllowed_of_avoider
#print axioms outcome_of_left_conflict

end Erdos107Endpoint
