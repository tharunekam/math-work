module
prelude
public import Init
@[expose] public section

namespace Erdos41.FiniteMomentObstruction

structure Pt where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

def gamma (p a : Nat) : Pt := ⟨a%p,(a*a)%p,(a*a*a)%p⟩

def sum3 (p : Nat) (a b c : Pt) : Pt :=
  ⟨(a.x+b.x+c.x)%p,(a.y+b.y+c.y)%p,(a.z+b.z+c.z)%p⟩

def B3 (p : Nat) (P : Pt → Prop) : Prop :=
  ∀ a b c d e f, P a → P b → P c → P d → P e → P f →
    sum3 p a b c=sum3 p d e f → [a,b,c].Perm [d,e,f]

def site (p : Nat) (seed : List Nat) (i : Nat) : Pt :=
  gamma p (seed[i]?.getD 0)

def oldOrNew (p : Nat) (seed : List Nat) (w : Pt) (i : Nat) : Pt :=
  if i = seed.length then w else site p seed i

/-- The low three nibbles give old indices. The upper two may also use the new point. -/
def checkedAt (p : Nat) (seed : List Nat) (w : Pt) (d : Nat) : Bool :=
  decide (w=gamma p w.x) ||
  decide (sum3 p w (oldOrNew p seed w (d/4096%16)) (oldOrNew p seed w (d/65536%16)) =
    sum3 p (site p seed (d%16)) (site p seed (d/16%16)) (site p seed (d/256%16)))

def checkedX (p : Nat) (seed : List Nat) (table : Nat → Nat → Nat → Nat) (x : Nat) : Bool :=
  (List.range p).all fun y =>
    (List.range p).all fun z => checkedAt p seed ⟨x,y,z⟩ (table x y z)

def check (p : Nat) (seed : List Nat) (table : Nat → Nat → Nat → Nat) : Bool :=
  (List.range p).all (checkedX p seed table)

private theorem supported_site {p : Nat} {seed : List Nat} {P : Pt → Prop}
    (default : P (gamma p 0)) (hs : ∀ a ∈ seed, P (gamma p a)) (i : Nat) :
    P (site p seed i) := by
  unfold site
  cases h : seed[i]? with
  | none => exact default
  | some a =>
    apply hs a
    exact List.mem_of_getElem? h

private theorem point_on_curve {p : Nat} {seed : List Nat} {P : Pt → Prop} (hp : B3 p P)
    (default : P (gamma p 0)) (hs : ∀ a ∈ seed, P (gamma p a)) (w : Pt) (hw : P w)
    (d : Nat) (h : checkedAt p seed w d=true) : ∃ a, w=gamma p a := by
  unfold checkedAt at h
  rcases Bool.or_eq_true_iff.mp h with first|eq
  · exact ⟨w.x,of_decide_eq_true first⟩
  · have old := supported_site default hs
    have either (i : Nat) : P (oldOrNew p seed w i) := by
      unfold oldOrNew
      split <;> first | exact hw | exact old i
    have perm := hp _ _ _ _ _ _ hw (either _) (either _) (old _) (old _) (old _)
      (of_decide_eq_true eq)
    have mem := perm.mem_iff.mp (List.mem_cons_self (a := w))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with a|a|a <;> exact ⟨_,a⟩

theorem contains_only_curve {p : Nat} {seed : List Nat} {P : Pt → Prop}
    (table : Nat → Nat → Nat → Nat) (certificate : check p seed table=true)
    (hp : B3 p P) (default : P (gamma p 0)) (hs : ∀ a ∈ seed, P (gamma p a))
    (w : Pt) (bounds : w.x<p ∧ w.y<p ∧ w.z<p) (hw : P w) : ∃ a, w=gamma p a := by
  have x := List.all_eq_true.mp certificate w.x (List.mem_range.mpr bounds.1)
  have y := List.all_eq_true.mp x w.y (List.mem_range.mpr bounds.2.1)
  have z := List.all_eq_true.mp y w.z (List.mem_range.mpr bounds.2.2)
  exact point_on_curve hp default hs w hw _ z

end Erdos41.FiniteMomentObstruction
#print axioms Erdos41.FiniteMomentObstruction.contains_only_curve
