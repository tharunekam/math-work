import Init

namespace RootedSigned464

def trits : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1, k, x, y => ((x % 3 + k * (y % 3)) % 3) + 3 * trits n k (x/3) (y/3)

def add (a b : Nat) := trits 7 1 a b
def sub (a b : Nat) := trits 7 2 a b
def axis (a b : Nat) := min (sub a b) (sub b a)
def leastSide (a b c : Nat) := min (axis a b) (min (axis b c) (axis c a))
def total (a b c : Nat) := add a (add b c)

/-- Marked planes in a regular translation realization satisfy these two
incidence implications on the 2187 physical points. -/
structure Geometry where
  signed : Nat → Nat
  member : Nat → Nat → Prop
  line : ∀ f a b c, a < 2187 → b < 2187 → c < 2187 →
    a ≠ b → b ≠ c → c ≠ a →
    signed (leastSide a b c) = total a b c → member f a →
    (member f b ↔ member f c)
  common : ∀ f g t a b c, t < 2187 → a < 2187 → b < 2187 → c < 2187 →
    a ≠ b → b ≠ c → c ≠ a → signed (leastSide a b c) ≠ total a b c →
    member f a → member g (sub a t) → member f b → member g (sub b t) →
    member f c → member g (sub c t) →
    ∀ x, x < 2187 → (member f x ↔ member g (sub x t))

/-- Fourteen physical incidence literals and four class equivalences of the
original specimen. All coordinates use the same seven base-three digits. -/
structure OriginalFacts (G : Geometry) : Prop where
  anchor87 : G.member 87 560
  point87 : G.member 87 1217
  anchor373 : G.member 373 328
  point373 : G.member 373 1858
  anchor1813 : G.member 1813 0
  exterior1813 : ¬ G.member 1813 765
  anchor2476 : G.member 2476 0
  zero373 : G.member 373 0
  common46 : G.member 46 1835
  common373 : G.member 373 1800
  zero46 : G.member 46 0
  anchor1851 : G.member 1851 251
  point1851 : G.member 1851 515
  exterior1851 : ¬ G.member 1851 1586
  same1148 : G.member 1813 1148 ↔ G.member 2476 1148
  firstCommon : G.member 87 949 ↔ G.member 46 35
  secondCommon : G.member 87 949 ↔ G.member 46 491
  outside58 : G.member 2476 765 ↔ G.member 373 58

theorem signed273_ne_1617 (G : Geometry) (F : OriginalFacts G) :
    G.signed 273 ≠ 1617 := by
  intro proposed
  have h := G.line 1851 251 515 1586 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (show G.signed 273 = 1617 from proposed) F.anchor1851
  exact F.exterior1851 (h.mp F.point1851)

theorem signed464_ne_1913 (G : Geometry) (F : OriginalFacts G) :
    G.signed 464 ≠ 1913 := by
  intro proposed
  have l87 := G.line 87 560 1217 949 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (show G.signed 464 = 1913 from proposed) F.anchor87
  have l373 := G.line 373 328 546 1858 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (show G.signed 464 = 1913 from proposed) F.anchor373
  have l1813 := G.line 1813 0 765 1148 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (show G.signed 464 = 1913 from proposed) F.anchor1813
  have l2476 := G.line 2476 0 765 1148 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (show G.signed 464 = 1913 from proposed) F.anchor2476
  have agreement := G.common 46 373 35 35 491 1835
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (show G.signed 273 ≠ 1617 from signed273_ne_1617 G F)
    (F.firstCommon.mp (l87.mp F.point87)) F.zero373
    (F.secondCommon.mp (l87.mp F.point87)) (l373.mpr F.point373)
    F.common46 F.common373
  have h58 : G.member 373 58 := (agreement 0 (by decide)).mp F.zero46
  exact F.exterior1813 (l1813.mpr (F.same1148.mpr (l2476.mp (F.outside58.mpr h58))))

end RootedSigned464

#print axioms RootedSigned464.signed273_ne_1617
#print axioms RootedSigned464.signed464_ne_1913
