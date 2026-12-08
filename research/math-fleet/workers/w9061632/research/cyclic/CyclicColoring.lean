module
public import Init

public section
namespace E19Cyclic

/-- The smaller endpoint comes first in an uncovered pair. -/
inductive Line (B : Type) where
  | pair (x y : Fin 13)
  | large (b : B)
  deriving DecidableEq

def through {B : Type} (sites : B → Fin 13 → Prop) (v : Fin 13) : Line B → Prop
  | .pair x y => v = x ∨ v = y
  | .large b => sites b v

def valid {B : Type} (sites : B → Fin 13 → Prop) : Line B → Prop
  | .pair x y => x < y ∧ ¬ ∃ b, sites b x ∧ sites b y
  | .large _ => True

def color {B : Type} (label : Fin 13 → Fin 13) (largeColor : B → Fin 13) : Line B → Fin 13
  | .pair x y => label x + label y
  | .large b => largeColor b

private theorem comm (a b : Fin 13) : a + b = b + a := by
  apply Fin.ext
  simp only [Fin.val_add,Nat.add_comm]

private theorem cancel (a b c : Fin 13) (h : a + b = a + c) : b = c := by
  apply Fin.ext
  have hh := congrArg Fin.val h
  change (a.val + b.val) % 13 = (a.val + c.val) % 13 at hh
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

private theorem pair_eq (label : Fin 13 → Fin 13) (inj : ∀ {x y}, label x = label y → x = y)
    {x y z w v : Fin 13} (hxy : x < y) (hzw : z < w)
    (p : v = x ∨ v = y) (q : v = z ∨ v = w)
    (same : label x + label y = label z + label w) : x = z ∧ y = w := by
  rcases p with hx | hy <;> rcases q with hz | hw
  · obtain rfl : x = z := hx.symm.trans hz
    exact ⟨rfl, inj (cancel _ _ _ same)⟩
  · obtain rfl : x = w := hx.symm.trans hw
    have e : y = z := inj (cancel _ _ _ (same.trans (comm _ _)))
    omega
  · obtain rfl : y = z := hy.symm.trans hz
    have e : x = w := inj (cancel _ _ _ ((comm _ _).trans same))
    omega
  · obtain rfl : y = w := hy.symm.trans hw
    exact ⟨inj (cancel _ _ _ ((comm _ _).trans (same.trans (comm _ _)))),rfl⟩

/-- At a vertex of a large line, its cyclic color may pair that vertex only
with itself or with a vertex whose pair has already been covered. -/
theorem proper {B : Type} (sites : B → Fin 13 → Prop) (label : Fin 13 → Fin 13)
    (inj : ∀ {x y}, label x = label y → x = y) (largeColor : B → Fin 13)
    (allowed : ∀ b v w, sites b v → label v + label w = largeColor b →
      v = w ∨ ∃ d, sites d v ∧ sites d w)
    (different : ∀ b d v, sites b v → sites d v → largeColor b = largeColor d → b = d)
    (l m : Line B) (hl : valid sites l) (hm : valid sites m) (v : Fin 13)
    (useL : through sites v l) (useM : through sites v m)
    (same : color label largeColor l = color label largeColor m) : l = m := by
  have noPair (x y : Fin 13) (b : B) (ok : x < y ∧ ¬ ∃ d, sites d x ∧ sites d y)
      (meet : v = x ∨ v = y) (vb : sites b v) (eq : label x + label y = largeColor b) : False := by
    rcases meet with h | h
    · subst v
      rcases allowed b x y vb eq with e | covered
      · exact (Fin.ne_of_lt ok.1) e
      · exact ok.2 covered
    · subst v
      rcases allowed b y x vb ((comm _ _).trans eq) with e | ⟨d,dy,dx⟩
      · exact (Fin.ne_of_lt ok.1) e.symm
      · exact ok.2 ⟨d,dx,dy⟩
  cases l with
  | pair x y =>
    cases m with
    | pair z w =>
      obtain ⟨rfl,rfl⟩ := pair_eq label inj hl.1 hm.1 useL useM same
      rfl
    | large b => exact (noPair x y b hl useL useM same).elim
  | large b =>
    cases m with
    | pair x y => exact (noPair x y b hm useM useL same.symm).elim
    | large d => exact congrArg Line.large (different b d v useL useM same)

#print axioms proper
end E19Cyclic
