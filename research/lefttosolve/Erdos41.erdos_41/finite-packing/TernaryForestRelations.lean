module
prelude
public import Init.Data.Int.Lemmas
public import Init.RCases
public import Init.Omega

@[expose] public section
namespace Erdos41.TernaryForestRelations

inductive Tree where
  | leaf
  | node (coeff : Int) (left middle right : Tree)
deriving Inhabited

/-- Absolute coefficient mass of the sum of prescribed four-term equations. -/
def mass : Tree → Nat
  | .leaf => 0
  | .node b l m r => b.natAbs + mass l + mass m + mass r

/-- Absolute vertex coefficients after adding all the equations; a nonroot
vertex gets its parent's coefficient and its own. -/
def boundary (incoming : Int) : Tree → Nat
  | .leaf => incoming.natAbs
  | .node b l m r => (incoming+b).natAbs + boundary b l + boundary b m + boundary b r

def part (f : Int → Nat) (on : Bool) : Tree → Nat
  | .leaf => 0
  | .node b l m r => (if on then f b else 0) +
      part f (!on) l + part f (!on) m + part f (!on) r

private theorem abs_pos_neg (a : Int) : a.natAbs = a.toNat + (-a).toNat := by
  cases a <;> simp

private theorem tri (a b : Int) : a.natAbs ≤ (a+b).natAbs+b.natAbs := by
  have h := Int.natAbs_add_le (a+b) (-b)
  rw [show a+b+ -b=a by omega] at h
  simpa using h

/-- This coarse bound suffices to force a six-slot relation to use at most
three star-equation units, independently of all cancellations. -/
theorem incidence (incoming : Int) (t : Tree) :
    incoming.natAbs + 2*mass t ≤ boundary incoming t := by
  induction t generalizing incoming with
  | leaf => simp [mass,boundary]
  | node b l m r il im ir =>
    have L := il b
    have M := im b
    have R := ir b
    have h := tri incoming b
    simp only [mass,boundary]
    omega

private theorem part_add (f g : Int → Nat) (on : Bool) (t : Tree) :
    part (fun z => f z+g z) on t = part f on t + part g on t := by
  induction t generalizing on with
  | leaf => rfl
  | node b l m r il im ir =>
    cases on <;> simp [part,il,im,ir] <;> omega

private theorem total (on : Bool) (t : Tree) :
    mass t = part Int.natAbs on t + part Int.natAbs (!on) t := by
  induction t generalizing on with
  | leaf => rfl
  | node b l m r il im ir =>
    have L := il (!on)
    have M := im (!on)
    have R := ir (!on)
    cases on <;> simp [part,mass] at L M R ⊢ <;> omega

private theorem split (on : Bool) (t : Tree) :
    part Int.natAbs on t = part Int.toNat on t + part (fun x : Int => (-x).toNat) on t := by
  have f : Int.natAbs = (fun x : Int => x.toNat + (-x).toNat) :=
    funext abs_pos_neg
  rw [f,part_add]

/-- With one parity absent, adjacent star coefficients cannot both be
nonzero, so every incident coefficient is counted at its full weight. -/
theorem one_colour (on : Bool) (incoming : Int) (t : Tree)
    (zero : part Int.natAbs on t = 0) (prior : on=false → incoming=0) :
    boundary incoming t = incoming.natAbs + 4*mass t := by
  induction t generalizing on incoming with
  | leaf => simp [boundary,mass]
  | node b l m r il im ir =>
    cases on with
    | true =>
      change b.natAbs + part Int.natAbs false l + part Int.natAbs false m +
        part Int.natAbs false r = 0 at zero
      have bz : b.natAbs=0 := by omega
      have bzero : b=0 := Int.natAbs_eq_zero.mp bz
      have L := il false b (by omega) (fun _ => bzero)
      have M := im false b (by omega) (fun _ => bzero)
      have R := ir false b (by omega) (fun _ => bzero)
      subst b
      simp [boundary,mass,L,M,R] <;> omega
    | false =>
      have iz := prior rfl
      subst incoming
      change 0 + part Int.natAbs true l + part Int.natAbs true m +
        part Int.natAbs true r = 0 at zero
      have L := il true b (by omega) (by simp)
      have M := im true b (by omega) (by simp)
      have R := ir true b (by omega) (by simp)
      simp [boundary,mass,L,M,R] <;> omega

/-- Every nonzero integral relation preserving the two alternating
four-sum labels needs at least eight site occurrences in total. -/
theorem no_six (t : Tree)
    (balanced : ∀ on, part Int.toNat on t = part (fun x : Int => (-x).toNat) on t)
    (six : boundary 0 t ≤ 6) : mass t = 0 := by
  have lower := incidence 0 t
  have M := total true t
  have E := split true t
  have O := split false t
  have eb := balanced true
  have ob := balanced false
  simp only [Bool.not_true] at M
  have somezero : part Int.natAbs true t = 0 ∨ part Int.natAbs false t=0 := by omega
  rcases somezero with he | ho
  · have x := one_colour true 0 t he (by simp)
    omega
  · have x := one_colour false 0 t ho (by simp)
    omega

end Erdos41.TernaryForestRelations
#print axioms Erdos41.TernaryForestRelations.incidence
#print axioms Erdos41.TernaryForestRelations.one_colour
#print axioms Erdos41.TernaryForestRelations.no_six
