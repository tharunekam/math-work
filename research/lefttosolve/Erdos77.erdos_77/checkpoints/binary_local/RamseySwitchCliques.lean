prelude
import RamseySwitchMajority
import BinaryIsotropic
import BinaryScales

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin dot duplicate duplicate_injective duplicate_orthogonal)
open Erdos77BinaryScale (exponent exponent_bounds)

/-- A genuine copy of the indicated complete graph on k distinct actual
vertices, represented by a Fin k-indexed injective map. -/
def HasClique (n : Nat) (f : Cube n → Bool) (c : Bool) (k : Nat) : Prop :=
  ∃p : Fin k → Cube n, Function.Injective p ∧ ∀i j, i≠j → Edge n f c (p i) (p j)

/-- A base monochromatic affine cube retains a clique of at least half its
order under every Seidel switch. The retained vertices all have one switch bit. -/
theorem retained_clique (n t k : Nat) (hsize : 2*k≤2^t) (f : Cube n → Bool) (c : Bool)
    (p : Cube t → Cube n) (inj : Function.Injective p) (nz : ∀x, p x≠origin n)
    (raw : ∀x y, dot n (p x) (p y)=c) : HasClique n f c k := by
  obtain ⟨b,z,hz,good⟩:=majority_embedding t k hsize (fun x => f (p x))
  refine ⟨fun i => p (z i),inj.comp hz,?_⟩
  intro i j ne
  refine ⟨nz _,nz _,fun h => ne (hz (inj h)),?_⟩
  unfold shade
  rw [good i,good j,raw]
  cases b <;> cases c <;> rfl

def affinePin (t : Nat) (c : Bool) (x : Cube t) : Cube (2*t+2) := (true,!c,duplicate t x)

private theorem affine_inj (t : Nat) (c : Bool) : Function.Injective (affinePin t c) :=
  fun _ _ h => duplicate_injective t (congrArg (fun z : Cube (2*t+2) => z.2.2) h)

private theorem affine_nonzero (t : Nat) (c : Bool) (x : Cube t) : affinePin t c x≠origin (2*t+2) :=
  fun h => Bool.noConfusion (congrArg Prod.fst h)

private theorem affine_dot (t : Nat) (c : Bool) (x y : Cube t) :
    dot (2*t+2) (affinePin t c x) (affinePin t c y)=c := by
  change ((true && true) ^^ ((!c && !c) ^^ dot (2*t) (duplicate t x) (duplicate t y)))=c
  rw [duplicate_orthogonal]
  cases c <;> rfl

theorem even_switched_clique (t k : Nat) (hsize : 2*k≤2^t) (f : Cube (2*t+2) → Bool) (c : Bool) :
    HasClique (2*t+2) f c k :=
  retained_clique _ t k hsize f c (affinePin t c) (affine_inj t c) (affine_nonzero t c) (affine_dot t c)

theorem odd_switched_clique (t k : Nat) (hsize : 2*k≤2^t) (f : Cube (2*t+3) → Bool) (c : Bool) :
    HasClique (2*t+3) f c k := by
  let p (x : Cube t) : Cube (2*t+3):=(false,affinePin t c x)
  apply retained_clique _ t k hsize f c p
  · intro x y eq
    exact affine_inj t c (congrArg Prod.snd eq)
  · intro x eq
    exact affine_nonzero t c x (congrArg Prod.snd eq)
  · intro x y
    change (false ^^ dot (2*t+2) (affinePin t c x) (affinePin t c y))=c
    rw [Bool.false_xor,affine_dot]

private theorem room (t : Nat) (ht : 6≤t) : 6*t+10≤2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : 6≤t
    · have p:=ih h
      rw [Nat.pow_succ]
      omega
    · have eq : t=5 := by omega
      subst t
      decide

/-- At every k≥21 in the candidate oscillatory family, no choice of switch
can keep either forbidden color out: each has a genuine injective K_k copy.
This assertion requires no degree, pair, triple, or fourth-predecessor cap. -/
theorem all_switches_contain_both (k : Nat) (hk : 21≤k) :
    ∀f : Cube (exponent k) → Bool, ∀c, HasClique (exponent k) f c k := by
  let t:=exponent k/2-1
  have ex:=(exponent_bounds k).1
  have shape : exponent k=2*t+2 ∨ exponent k=2*t+3 := by dsimp [t]; omega
  have rt : 6≤t := by dsimp [t]; omega
  have sz : 2*k≤2^t := by have h:=room t rt; omega
  rcases shape with even|odd
  · rw [even]
    exact even_switched_clique t k sz
  · rw [odd]
    exact odd_switched_clique t k sz

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.retained_clique
#print axioms Erdos77SwitchRigidity.even_switched_clique
#print axioms Erdos77SwitchRigidity.odd_switched_clique
#print axioms Erdos77SwitchRigidity.all_switches_contain_both
