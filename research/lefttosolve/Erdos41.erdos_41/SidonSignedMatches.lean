module
prelude
public import Init
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.SidonSignedMatches

def PairUnique (P : Nat → Prop) : Prop :=
  ∀ a b c d,P a → P b → P c → P d → a+b=c+d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

structure Row where
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq

structure Valid (P : Nat → Prop) (target : Int) (r : Row) : Prop where
  ha : P r.a
  hb : P r.b
  hc : P r.c
  sorted : r.a≤r.b
  ca : r.c≠r.a
  cb : r.c≠r.b
  total : (r.a : Int)+r.b-r.c=target

def Positive (r : Row) (v : Nat) : Prop := v=r.a ∨ v=r.b
instance (r : Row) (v : Nat) : Decidable (Positive r v) :=
  inferInstanceAs (Decidable (v=r.a ∨ v=r.b))

def Site (r : Row) (v : Nat) : Prop := Positive r v ∨ v=r.c
def Arc (r s : Row) : Prop := Positive s r.c

instance (r s : Row) : Decidable (Arc r s) := inferInstanceAs (Decidable (Positive s r.c))

private theorem row_eq {r s : Row} (a : r.a=s.a) (b : r.b=s.b) (c : r.c=s.c) : r=s := by
  cases r
  cases s
  cases a
  cases b
  cases c
  rfl

theorem negative_readback {P : Nat → Prop} (sidon : PairUnique P) {t : Int} {r s : Row}
    (hr : Valid P t r) (hs : Valid P t s) (shared : r.c=s.c) : r=s := by
  have h₁ := hr.total
  have h₂ := hs.total
  have order₁ := hr.sorted
  have order₂ := hs.sorted
  have sum : r.a+r.b=s.a+s.b := by omega
  rcases sidon _ _ _ _ hr.ha hr.hb hs.ha hs.hb sum with h|h
  · exact row_eq h.1 h.2 shared
  · obtain ⟨ab,ba⟩ := h
    exact row_eq (by omega) (by omega) shared

private theorem other {P : Nat → Prop} {t : Int} {r : Row} (hr : Valid P t r)
    {v : Nat} (hit : Positive r v) :
    ∃ u,P u ∧ u≠r.c ∧ r.a+r.b=v+u := by
  rcases hit with e|e
  · exact ⟨r.b,hr.hb,Ne.symm hr.cb,by omega⟩
  · exact ⟨r.a,hr.ha,Ne.symm hr.ca,by omega⟩

theorem positive_readback {P : Nat → Prop} (sidon : PairUnique P) {t : Int} {r s : Row}
    (hr : Valid P t r) (hs : Valid P t s) {v : Nat}
    (first : Positive r v) (second : Positive s v) : r=s := by
  obtain ⟨x,hx,nx,rx⟩ := other hr first
  obtain ⟨y,hy,_,sy⟩ := other hs second
  have h₁ := hr.total
  have h₂ := hs.total
  have bal : x+s.c=y+r.c := by omega
  rcases sidon _ _ _ _ hx hs.hc hy hr.hc bal with h|h
  · exact negative_readback sidon hr hs h.2.symm
  · exact False.elim (nx h.1)

/-- Every intersection of distinct proper representations is directed from
the negative site of one to a positive site of the other. -/
theorem orient {P : Nat → Prop} (sidon : PairUnique P) {t : Int} {r s : Row}
    (hr : Valid P t r) (hs : Valid P t s) (distinct : r≠s) {v : Nat}
    (a : Site r v) (b : Site s v) : Arc r s ∨ Arc s r := by
  rcases a with pa|ce
  · rcases b with pb|de
    · exact False.elim (distinct (positive_readback sidon hr hs pa pb))
    · right
      change Positive r s.c
      rw [← de]
      exact pa
  · rcases b with pb|de
    · left
      change Positive s r.c
      rw [← ce]
      exact pb
    · exact False.elim (distinct (negative_readback sidon hr hs (ce.symm.trans de)))

/-- Thus every induced representation graph has at most one outgoing
neighbor per vertex, including when the positive summands are equal. -/
theorem functional {P : Nat → Prop} (sidon : PairUnique P) {t : Int} {r s u : Row}
    (hs : Valid P t s) (hu : Valid P t u) (one : Arc r s) (two : Arc r u) : s=u :=
  positive_readback sidon hs hu one two

end Erdos41.SidonSignedMatches
#print axioms Erdos41.SidonSignedMatches.negative_readback
#print axioms Erdos41.SidonSignedMatches.positive_readback
#print axioms Erdos41.SidonSignedMatches.orient
#print axioms Erdos41.SidonSignedMatches.functional
