import PositiveGramPacket

namespace Erdos132.ConicGram
open Erdos132.ReflectedSparse (Poly constant add sub mul isZero)
open Erdos132.PositiveGramPacket (hue)
open Erdos132.ReflectedPattern (digit)

structure Linear where
  a : Int
  b : Int
  c : Int

structure Quadratic where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

structure Family where
  sourceWord : Nat
  sites : List Nat
  hues : List Nat
  first : Nat
  second : Nat
  scale : Int
  linear : List Linear
  quad : Quadratic
  base : Int × Int

def originalSite (F : Family) (i : Nat) := F.sites.getD i 0
def originalHue (F : Family) (i : Nat) := F.hues.getD i 0
def line (F : Family) (i : Nat) := F.linear.getD i ⟨0,0,0⟩

def linPoly (v : Linear) (u w : Poly) : Poly :=
  add (add (mul (constant v.a) u) (mul (constant v.b) w)) (constant v.c)

def quadPoly (v : Quadratic) (u w : Poly) : Poly :=
  add (add (add (mul (constant v.a) (mul u u)) (mul (constant v.b) (mul u w)))
      (mul (constant v.c) (mul w w))) (linPoly ⟨v.d,v.e,v.f⟩ u w)

def paletteGoal (F : Family) (i : Nat) : Poly :=
  sub (mul (constant F.scale) (hue i)) (linPoly (line F i) (hue F.first) (hue F.second))

def conicGoal (F : Family) : Poly := quadPoly F.quad (hue F.first) (hue F.second)

def supported (P : PositiveGramPacket.Packet) (g : Poly) : Bool :=
  isZero g || P.goals.any (fun a=>isZero (sub g a.2))

def checked (F : Family) (P : PositiveGramPacket.Packet) : Bool :=
  decide (P.n=7 ∧ P.k=5 ∧ 0<F.scale ∧ F.first<5 ∧ F.second<5 ∧ F.linear.length=5) &&
  (List.range 5).all (fun i=>supported P (paletteGoal F i)) && supported P (conicGoal F)

def reindexed (F : Family) (P : PositiveGramPacket.Packet) : Prop :=
  P.n=7 ∧ P.k=5 ∧
  (∀ i : Fin 7, originalSite F i<7) ∧
  (∀ i j : Fin 7, i≠j → originalSite F i≠originalSite F j) ∧
  (∀ i : Fin 5, originalHue F i<5) ∧
  (∀ i j : Fin 5, i≠j → originalHue F i≠originalHue F j) ∧
  ∀ i j : Fin 7, i≠j →
    digit 7 F.sourceWord (originalSite F i) (originalSite F j) = originalHue F (digit 7 P.word i j %5)

instance (F : Family) (P : PositiveGramPacket.Packet) : Decidable (reindexed F P) := by
  unfold reindexed
  infer_instance

end Erdos132.ConicGram
