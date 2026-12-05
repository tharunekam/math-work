import EisensteinTrianglePairs
import EisensteinSectorCertificate

namespace Erdos132.EisensteinMaximalSupport

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinExtremalWords
open Erdos132.EisensteinTipExtrema Erdos132.EisensteinTrianglePairs Erdos132.EisensteinSectorCertificate

/-- A quadratic norm maximizer strictly exposes its own difference vector. -/
theorem exposed (d y : Site) (top : size y≤size d) (different : y≠d) : polar d y<polar d d := by
  have nonzero : minus y d≠(0,0) := by
    intro e
    apply different
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    apply Prod.ext <;> dsimp [minus] at a b ⊢ <;> omega
  have pos := size_pos nonzero
  have identity : size (minus y d)=size y+size d-polar d y := by
    dsimp [size,normSq,minus,polar]
    grind
  have self : polar d d=2*size d := by
    dsimp [polar,size,normSq]
    grind
  omega

theorem vector_projection (n o : Site) (k : Nat) (p q : Site) :
    polar n (vector o k p q)=polar n o+polar n (stretch k p)-polar n (stretch k q) := by
  unfold vector
  rw [stretch_minus]
  dsimp [polar,plus,minus]
  grind

private theorem vector_left_eq {o p r q : Site} {k : Nat}
    (e : vector o k p q=vector o k r q) : p=r := by
  unfold vector at e
  simp only [stretch_minus] at e
  apply stretch_injective k
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [plus,minus] at a b
  apply Prod.ext <;> omega

private theorem vector_right_eq {o q r p : Site} {k : Nat}
    (e : vector o k p q=vector o k p r) : q=r := by
  unfold vector at e
  simp only [stretch_minus] at e
  apply stretch_injective k
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [plus,minus] at a b
  apply Prod.ext <;> omega

def StrictHigh (n : Site) (k : Nat) (w : List Bool) (s : Tip) :=
  ∀ (a : List Bool) (i : Tip), a.length=w.length → encode a i≠encode w s →
    polar n (stretch k (encode a i))<polar n (stretch k (encode w s))

def StrictLow (n : Site) (k : Nat) (w : List Bool) (s : Tip) :=
  ∀ (a : List Bool) (i : Tip), a.length=w.length → encode a i≠encode w s →
    polar n (stretch k (encode w s))<polar n (stretch k (encode a i))

theorem unique_endpoints (o : Site) (k : Nat) (w v : List Bool) (s t : Tip)
    (top : Top o k w v s t) :
    let d := vector o k (encode w s) (encode v t)
    StrictHigh d k w s ∧ StrictLow d k v t := by
  let d := vector o k (encode w s) (encode v t)
  constructor
  · intro a i len ne
    have mx := top a v len rfl i t
    have h := exposed d (vector o k (encode a i) (encode v t)) mx (fun e => ne (vector_left_eq e))
    change polar d (vector o k (encode a i) (encode v t)) < polar d (vector o k (encode w s) (encode v t)) at h
    rw [vector_projection d o k (encode a i) (encode v t), vector_projection d o k (encode w s) (encode v t)] at h
    change polar d (stretch k (encode a i)) < polar d (stretch k (encode w s))
    omega
  · intro a i len ne
    have mx := top w a rfl len s i
    have h := exposed d (vector o k (encode w s) (encode a i)) mx (fun e => ne (vector_right_eq e))
    change polar d (vector o k (encode w s) (encode a i)) < polar d (vector o k (encode w s) (encode v t)) at h
    rw [vector_projection d o k (encode w s) (encode a i), vector_projection d o k (encode w s) (encode v t)] at h
    change polar d (stretch k (encode v t)) < polar d (stretch k (encode a i))
    omega

end Erdos132.EisensteinMaximalSupport

#print axioms Erdos132.EisensteinMaximalSupport.unique_endpoints
