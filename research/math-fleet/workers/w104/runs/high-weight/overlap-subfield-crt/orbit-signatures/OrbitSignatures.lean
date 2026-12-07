import Mathlib

namespace MathFleet.W104.OrbitSignatures

/-- At any triple overlap the phase difference is a cocycle, since the
    local cyclic action on units is free. -/
theorem phase_cocycle {G X : Type*} [AddGroup G]
    (act : G → X → X)
    (compose : ∀ a b x, act (a+b) x = act a (act b x))
    (free : ∀ (a b : G) (x : X), act a x = act b x → a=b)
    {a b c : G} {x y z : X}
    (hxy : act a x = y) (hyz : act b y = z) (hxz : act c x = z) :
    b+a=c := by
  apply free (b+a) c x
  rw [compose, hxy, hyz, hxz]

/-- Two phase choices at a common prime-power pivot determine the
    pair phase at the same modulus. -/
theorem pivot_difference {G : Type*} [AddGroup G]
    {a b c : G} (h : b+c=a) : -b+a=c := by
  rw [← h, ← add_assoc, neg_add_cancel, zero_add]

def orbitKey (h d : ℕ) : ℕ :=
  (List.range h).foldl (fun a j => min a ((d * 2^j) % (2^h-1))) d

def compatible (g x y : ℕ) : Bool :=
  decide (orbitKey g (x % (2^g-1)) = orbitKey g (y % (2^g-1)))

def A4 : List ℕ := [7]
def A6 : List ℕ := [5,13,31]
def A10 : List ℕ := [5,13,17,29,79,103,149,181,205,223,247,367,511]
def A14 : List ℕ := [5,13,17,65,205,241,319,979,1339,2773,2893,3277,8191]
def A15 : List ℕ := [3,5,13,17,129,131,241,255,383,1371,1935,2033,2523,3657,3671,4791,4815,5851,6555,10923,16383]
def A21 : List ℕ := [3,5,13,17,33,241,257,993,1025,1027,1055,2047,3071,8447,21867,63551,161339,169615,204007,225977,233131,300471,339373,370093,419431,699051,1048575]

def pairCount (g : ℕ) (a b : List ℕ) : ℕ :=
  (a.flatMap (fun x => b.filter (fun y => compatible g x y))).length

def tripleCount (g12 g13 g23 : ℕ) (a b c : List ℕ) : ℕ :=
  (a.flatMap (fun x => b.flatMap (fun y =>
    if compatible g12 x y then
      c.filter (fun z => compatible g13 x z && compatible g23 y z)
    else []))).length

theorem degree28_signature_count : pairCount 2 A4 A14 = 13 := by
  decide +kernel

theorem degree30_signature_count : tripleCount 2 3 5 A6 A10 A15 = 165 := by
  decide +kernel

theorem degree42_signature_count : tripleCount 2 3 7 A6 A14 A21 = 99 := by
  decide +kernel

#print axioms phase_cocycle
#print axioms pivot_difference
#print axioms degree28_signature_count
#print axioms degree30_signature_count
#print axioms degree42_signature_count
end MathFleet.W104.OrbitSignatures
