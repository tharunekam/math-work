import AffineWireTree

/-!
# Typed affine leaf decoding and semantic handler adapter

All form indices are checked at the point of reading. The decoder preserves
the policy order and the order and exact positive numerator of every generator.
A caller supplies a separate numerical leaf verifier and its soundness proof;
only then does successful parsing and checking imply a mathematical goal.
-/

namespace W22Vega13.AffineWireLeaf

open QuadraticCertificate AffineCodec AffineWireTree

def formAt (ctx : Context 13) (i : Fin ctx.length) : Linear 13 := (ctx.get i).form

theorem formAt_nonneg (ctx : Context 13) (x : Fin 13 → ℝ) (hc : Valid ctx x)
    (i : Fin ctx.length) : 0 ≤ evalLinear (formAt ctx i) x :=
  (hc _ (List.get_mem ..)).nonneg

inductive Generator (m : ℕ) where
  | product (numerator : ℕ) (first second : Fin m)
  | square (numerator : ℕ) (form : Linear 13)
  | density (numerator : ℕ)

structure Payload (m : ℕ) where
  policies : List (Policy m)
  generators : List (Generator m)

def readIndex (m : ℕ) : Reader (Fin m) := do
  let i ← readU
  if h : i < m then return ⟨i, h⟩ else reject

def readGenerator (m : ℕ) : Reader (Generator m) := do
  let tag ← readU
  let a ← readU
  if a = 0 then return ← reject
  match tag with
  | 0 => return .product a (← readIndex m) (← readIndex m)
  | 1 => return .square a (← readVector)
  | 2 => return .density a
  | _ => reject

def readLeaf (ctx : Context 13) : Reader (Payload ctx.length) := do
  let count ← readU
  if count = 0 then return ← reject
  let policies ← repeatRead (readPolicy (formAt ctx)) count
  let gens ← repeatRead (readGenerator ctx.length) (← readU)
  return ⟨policies, gens⟩

def products {m : ℕ} (p : Payload m) : List (ProductTerm m) :=
  p.generators.filterMap fun
    | .product a i j => some (a, i, j)
    | _ => none

def squares {m : ℕ} (p : Payload m) : List (SquareTerm 13) :=
  p.generators.filterMap fun
    | .square a f => some (a, f)
    | _ => none

def densityWeight {m : ℕ} (p : Payload m) : ℕ :=
  (p.generators.map fun
    | .density a => a
    | _ => 0).sum

abbrev Verifier := (ctx : Context 13) → Payload ctx.length → Bool

def handler (verify : Verifier) : Handler := fun ctx bytes =>
  match readLeaf ctx bytes with
  | none => none
  | some (p, rest) => if verify ctx p then some rest else none

theorem handler_sound (verify : Verifier) (goal : (Fin 13 → ℝ) → Prop)
    (verifySound : ∀ ctx p, verify ctx p = true → Solves ctx goal) :
    ∀ ctx bytes rest, handler verify ctx bytes = some rest → Solves ctx goal := by
  intro ctx bytes rest h
  cases hr : readLeaf ctx bytes with
  | none => simp [handler, hr] at h
  | some result =>
    obtain ⟨p, suffix⟩ := result
    by_cases hv : verify ctx p = true
    · exact verifySound ctx p hv
    · simp only [handler, hr, if_neg hv] at h
      cases h

theorem packet_sound (verify : Verifier) (goal : (Fin 13 → ℝ) → Prop)
    (verifySound : ∀ ctx p, verify ctx p = true → Solves ctx goal)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket (handler verify) v cell depth ctx bytes = true) : Solves ctx goal :=
  checkPacket_sound _ goal (handler_sound verify goal verifySound) v cell depth ctx bytes h

example : (readLeaf [] [0,0]).isNone := by decide
example : (readGenerator 2 [0,1,2,0]).isNone := by decide
example : (readGenerator 2 [0,1,0,2]).isNone := by decide
example : (readGenerator 2 [1,0,0]).isNone := by decide
example : (readGenerator 2 [3,1]).isNone := by decide

#print axioms readLeaf
#print axioms handler_sound
#print axioms packet_sound

end W22Vega13.AffineWireLeaf
