import CubeSatAxes
import LocalRup

/-! Finite five-cube obstruction for a rooted three-by-two complete bipartite
graph of far edge pairs in the empty/parallel-two/three face class. -/

namespace MathFleet.W58.FarCornerRup

open MathFleet.W58.LocalRup

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- The first and fourth flags are parallel, as are the middle two. -/
def good (a b c d : Bool) : Bool :=
  let s := a.toNat + b.toNat + c.toNat + d.toNat
  decide (s = 0 ∨ s = 3 ∨ (s = 2 ∧ a = d))

def around (side : Nat → Nat → Bool) : Prop :=
  ∀ (x : Fin 32) (i j : Fin 5), i < j →
    x.val.testBit i.val = false → x.val.testBit j.val = false →
    good (side x.val i.val) (side x.val j.val)
      (side (x.val + 2^i.val) j.val) (side (x.val + 2^j.val) i.val) = true

def rootType (side : Nat → Nat → Bool) : Prop :=
  ∀ i : Fin 5, side 0 i.val = decide (i.val < 3)

def cross (side : Nat → Nat → Bool) : Prop :=
  ∀ (i : Fin 3) (u : Fin 2),
    side (2^i.val) (u.val + 3) = true ∧ side (2^(u.val+3)) i.val = true

def slot (v : Nat → Bool) (x i : Nat) : Bool := v (CubeSat.edge 5 i x)

private theorem neq_not {s t : Bool} (h : s ≠ t) : s = !t := by
  cases s <;> cases t <;> simp_all

private theorem face_rule (v : Nat → Bool) (a b c d : Nat) (s t u z : Bool)
    (ha : good (v a) (v b) (v c) (v d) = true) (hb : good s t u z = false) :
    Holds v [(a,!s), (b,!t), (c,!u), (d,!z)] := by
  by_cases h₁ : v a = s
  · by_cases h₂ : v b = t
    · by_cases h₃ : v c = u
      · by_cases h₄ : v d = z
        · have he : good s t u z = true := by simpa only [h₁,h₂,h₃,h₄] using ha
          have hfalse : false = true := hb.symm.trans he
          contradiction
        · exact ⟨(d,!z), by simp, neq_not h₄⟩
      · exact ⟨(c,!u), by simp, neq_not h₃⟩
    · exact ⟨(b,!t), by simp, neq_not h₂⟩
  · exact ⟨(a,!s), by simp, neq_not h₁⟩

private theorem unit_rule (v : Nat → Bool) (a : Nat) (b : Bool)
    (h : v a = b) : Holds v [(a,b)] := ⟨(a,b), by simp, h⟩


private theorem face_at (v : Nat → Bool) (ha : around (slot v))
    (x : Fin 32) (i j : Fin 5) (a b c d : Nat)
    (legal : i < j ∧ x.val.testBit i.val = false ∧ x.val.testBit j.val = false)
    (indices : CubeSat.edge 5 i.val x.val = a ∧ CubeSat.edge 5 j.val x.val = b ∧
      CubeSat.edge 5 j.val (x.val + 2^i.val) = c ∧
      CubeSat.edge 5 i.val (x.val + 2^j.val) = d) :
    good (v a) (v b) (v c) (v d) = true := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := indices
  have hg := ha x i j legal.1 legal.2.1 legal.2.2
  simpa only [slot, ha₁, ha₂, ha₃, ha₄] using hg

private theorem root_at (v : Nat → Bool) (hr : rootType (slot v))
    (i : Fin 5) (a : Nat) (b : Bool)
    (layout : CubeSat.edge 5 i.val 0 = a ∧ decide (i.val < 3) = b) :
    v a = b := by
  obtain ⟨h₁, h₂⟩ := layout
  have hg := hr i
  simpa only [slot, h₁, h₂] using hg

private theorem cross_at (v : Nat → Bool) (hf : cross (slot v))
    (i : Fin 3) (u : Fin 2) (a b : Nat)
    (indices : CubeSat.edge 5 (u.val+3) (2^i.val) = a ∧
      CubeSat.edge 5 i.val (2^(u.val+3)) = b) :
    v a = true ∧ v b = true := by
  obtain ⟨h₁, h₂⟩ := indices
  have hg := hf i u
  simpa only [slot, h₁, h₂] using hg

private def c2 : Cl := [(0, false), (16, false), (17, true), (1, true)]
private def c8 : Cl := [(0, false), (16, false), (17, false), (1, false)]
private def c20 : Cl := [(4, false), (20, false), (21, true), (5, true)]
private def c26 : Cl := [(4, false), (20, false), (21, false), (5, false)]
private def c38 : Cl := [(8, false), (24, false), (25, true), (9, true)]
private def c44 : Cl := [(8, false), (24, false), (25, false), (9, false)]
private def c54 : Cl := [(12, false), (28, true), (29, true), (13, true)]
private def c56 : Cl := [(12, false), (28, false), (29, true), (13, true)]
private def c62 : Cl := [(12, false), (28, false), (29, false), (13, false)]
private def c74 : Cl := [(0, false), (32, false), (33, true), (2, true)]
private def c80 : Cl := [(0, false), (32, false), (33, false), (2, false)]
private def c92 : Cl := [(4, false), (36, false), (37, true), (6, true)]
private def c98 : Cl := [(4, false), (36, false), (37, false), (6, false)]
private def c110 : Cl := [(8, false), (40, false), (41, true), (10, true)]
private def c116 : Cl := [(8, false), (40, false), (41, false), (10, false)]
private def c128 : Cl := [(12, false), (44, false), (45, true), (14, true)]
private def c134 : Cl := [(12, false), (44, false), (45, false), (14, false)]
private def c154 : Cl := [(1, true), (50, false), (51, true), (5, true)]
private def c155 : Cl := [(1, false), (50, false), (51, true), (5, true)]
private def c159 : Cl := [(1, true), (50, false), (51, true), (5, false)]
private def c161 : Cl := [(1, false), (50, false), (51, false), (5, false)]
private def c163 : Cl := [(2, true), (52, false), (53, true), (6, true)]
private def c164 : Cl := [(2, false), (52, false), (53, true), (6, true)]
private def c168 : Cl := [(2, true), (52, false), (53, true), (6, false)]
private def c170 : Cl := [(2, false), (52, false), (53, false), (6, false)]
private def c180 : Cl := [(8, false), (56, true), (57, true), (12, true)]
private def c184 : Cl := [(8, false), (56, true), (57, false), (12, true)]
private def c190 : Cl := [(9, true), (58, false), (59, true), (13, true)]
private def c192 : Cl := [(9, true), (58, true), (59, false), (13, true)]
private def c193 : Cl := [(9, false), (58, true), (59, false), (13, true)]
private def c194 : Cl := [(9, true), (58, true), (59, true), (13, false)]
private def c196 : Cl := [(9, true), (58, true), (59, false), (13, false)]
private def c197 : Cl := [(9, false), (58, false), (59, false), (13, false)]
private def c198 : Cl := [(10, false), (60, true), (61, true), (14, true)]
private def c199 : Cl := [(10, true), (60, false), (61, true), (14, true)]
private def c203 : Cl := [(10, true), (60, true), (61, true), (14, false)]
private def c206 : Cl := [(10, false), (60, false), (61, false), (14, false)]
private def c226 : Cl := [(1, true), (66, false), (67, true), (9, true)]
private def c227 : Cl := [(1, false), (66, false), (67, true), (9, true)]
private def c231 : Cl := [(1, true), (66, false), (67, true), (9, false)]
private def c233 : Cl := [(1, false), (66, false), (67, false), (9, false)]
private def c235 : Cl := [(2, true), (68, false), (69, true), (10, true)]
private def c236 : Cl := [(2, false), (68, false), (69, true), (10, true)]
private def c240 : Cl := [(2, true), (68, false), (69, true), (10, false)]
private def c242 : Cl := [(2, false), (68, false), (69, false), (10, false)]
private def c261 : Cl := [(5, false), (74, true), (75, true), (13, true)]
private def c262 : Cl := [(5, true), (74, false), (75, true), (13, true)]
private def c263 : Cl := [(5, false), (74, false), (75, true), (13, true)]
private def c264 : Cl := [(5, true), (74, true), (75, false), (13, true)]
private def c265 : Cl := [(5, false), (74, true), (75, false), (13, true)]
private def c266 : Cl := [(5, true), (74, true), (75, true), (13, false)]
private def c268 : Cl := [(5, true), (74, true), (75, false), (13, false)]
private def c269 : Cl := [(5, false), (74, false), (75, false), (13, false)]
private def c270 : Cl := [(6, false), (76, true), (77, true), (14, true)]
private def c271 : Cl := [(6, true), (76, false), (77, true), (14, true)]
private def c272 : Cl := [(6, false), (76, false), (77, true), (14, true)]
private def c274 : Cl := [(6, false), (76, true), (77, false), (14, true)]
private def c275 : Cl := [(6, true), (76, true), (77, true), (14, false)]
private def c276 : Cl := [(6, true), (76, false), (77, true), (14, false)]
private def c277 : Cl := [(6, true), (76, true), (77, false), (14, false)]
private def c278 : Cl := [(6, false), (76, false), (77, false), (14, false)]
private def c290 : Cl := [(16, false), (32, false), (34, true), (18, true)]
private def c296 : Cl := [(16, false), (32, false), (34, false), (18, false)]
private def c308 : Cl := [(20, false), (36, false), (38, true), (22, true)]
private def c314 : Cl := [(20, false), (36, false), (38, false), (22, false)]
private def c326 : Cl := [(24, false), (40, false), (42, true), (26, true)]
private def c332 : Cl := [(24, false), (40, false), (42, false), (26, false)]
private def c342 : Cl := [(28, false), (44, true), (46, true), (30, true)]
private def c344 : Cl := [(28, false), (44, false), (46, true), (30, true)]
private def c346 : Cl := [(28, false), (44, true), (46, false), (30, true)]
private def c350 : Cl := [(28, false), (44, false), (46, false), (30, false)]
private def c370 : Cl := [(17, true), (49, false), (51, true), (21, true)]
private def c377 : Cl := [(17, false), (49, false), (51, false), (21, false)]
private def c379 : Cl := [(18, true), (52, false), (54, true), (22, true)]
private def c386 : Cl := [(18, false), (52, false), (54, false), (22, false)]
private def c396 : Cl := [(24, false), (56, true), (58, true), (28, true)]
private def c400 : Cl := [(24, false), (56, true), (58, false), (28, true)]
private def c406 : Cl := [(25, true), (57, false), (59, true), (29, true)]
private def c408 : Cl := [(25, true), (57, true), (59, false), (29, true)]
private def c410 : Cl := [(25, true), (57, true), (59, true), (29, false)]
private def c411 : Cl := [(25, true), (57, false), (59, true), (29, false)]
private def c412 : Cl := [(25, true), (57, true), (59, false), (29, false)]
private def c413 : Cl := [(25, false), (57, false), (59, false), (29, false)]
private def c414 : Cl := [(26, false), (60, true), (62, true), (30, true)]
private def c415 : Cl := [(26, true), (60, false), (62, true), (30, true)]
private def c417 : Cl := [(26, true), (60, true), (62, false), (30, true)]
private def c418 : Cl := [(26, false), (60, true), (62, false), (30, true)]
private def c419 : Cl := [(26, true), (60, true), (62, true), (30, false)]
private def c420 : Cl := [(26, true), (60, false), (62, true), (30, false)]
private def c421 : Cl := [(26, true), (60, true), (62, false), (30, false)]
private def c422 : Cl := [(26, false), (60, false), (62, false), (30, false)]
private def c442 : Cl := [(17, true), (65, false), (67, true), (25, true)]
private def c449 : Cl := [(17, false), (65, false), (67, false), (25, false)]
private def c451 : Cl := [(18, true), (68, false), (70, true), (26, true)]
private def c452 : Cl := [(18, false), (68, false), (70, true), (26, true)]
private def c458 : Cl := [(18, false), (68, false), (70, false), (26, false)]
private def c478 : Cl := [(21, true), (73, false), (75, true), (29, true)]
private def c479 : Cl := [(21, false), (73, false), (75, true), (29, true)]
private def c480 : Cl := [(21, true), (73, true), (75, false), (29, true)]
private def c482 : Cl := [(21, true), (73, true), (75, true), (29, false)]
private def c485 : Cl := [(21, false), (73, false), (75, false), (29, false)]
private def c486 : Cl := [(22, false), (76, true), (78, true), (30, true)]
private def c487 : Cl := [(22, true), (76, false), (78, true), (30, true)]
private def c490 : Cl := [(22, false), (76, true), (78, false), (30, true)]
private def c491 : Cl := [(22, true), (76, true), (78, true), (30, false)]
private def c493 : Cl := [(22, true), (76, true), (78, false), (30, false)]
private def c494 : Cl := [(22, false), (76, false), (78, false), (30, false)]
private def c514 : Cl := [(33, true), (49, false), (53, true), (37, true)]
private def c521 : Cl := [(33, false), (49, false), (53, false), (37, false)]
private def c523 : Cl := [(34, true), (50, false), (54, true), (38, true)]
private def c528 : Cl := [(34, true), (50, false), (54, true), (38, false)]
private def c530 : Cl := [(34, false), (50, false), (54, false), (38, false)]
private def c540 : Cl := [(40, false), (56, true), (60, true), (44, true)]
private def c544 : Cl := [(40, false), (56, true), (60, false), (44, true)]
private def c550 : Cl := [(41, true), (57, false), (61, true), (45, true)]
private def c557 : Cl := [(41, false), (57, false), (61, false), (45, false)]
private def c559 : Cl := [(42, true), (58, false), (62, true), (46, true)]
private def c566 : Cl := [(42, false), (58, false), (62, false), (46, false)]
private def c586 : Cl := [(33, true), (65, false), (69, true), (41, true)]
private def c593 : Cl := [(33, false), (65, false), (69, false), (41, false)]
private def c595 : Cl := [(34, true), (66, false), (70, true), (42, true)]
private def c602 : Cl := [(34, false), (66, false), (70, false), (42, false)]
private def c622 : Cl := [(37, true), (73, false), (77, true), (45, true)]
private def c629 : Cl := [(37, false), (73, false), (77, false), (45, false)]
private def c631 : Cl := [(38, true), (74, false), (78, true), (46, true)]
private def c638 : Cl := [(38, false), (74, false), (78, false), (46, false)]
private def c653 : Cl := [(48, true), (64, true), (72, true), (56, false)]
private def c655 : Cl := [(48, true), (64, true), (72, false), (56, false)]
private def c659 : Cl := [(49, false), (65, false), (73, true), (57, true)]
private def c665 : Cl := [(49, false), (65, false), (73, false), (57, false)]
private def c668 : Cl := [(50, false), (66, false), (74, true), (58, true)]
private def c674 : Cl := [(50, false), (66, false), (74, false), (58, false)]
private def c677 : Cl := [(51, false), (67, false), (75, true), (59, true)]
private def c686 : Cl := [(52, false), (68, false), (76, true), (60, true)]
private def c692 : Cl := [(52, false), (68, false), (76, false), (60, false)]
private def c701 : Cl := [(53, false), (69, false), (77, false), (61, false)]
private def c704 : Cl := [(54, false), (70, false), (78, true), (62, true)]
private def c710 : Cl := [(54, false), (70, false), (78, false), (62, false)]
private def c720 : Cl := [(0, true)]
private def c721 : Cl := [(16, true)]
private def c722 : Cl := [(32, true)]
private def c723 : Cl := [(48, false)]
private def c724 : Cl := [(64, false)]
private def c725 : Cl := [(49, true)]
private def c726 : Cl := [(4, true)]
private def c727 : Cl := [(65, true)]
private def c728 : Cl := [(8, true)]
private def c729 : Cl := [(50, true)]
private def c730 : Cl := [(20, true)]
private def c731 : Cl := [(66, true)]
private def c732 : Cl := [(24, true)]
private def c733 : Cl := [(52, true)]
private def c734 : Cl := [(36, true)]
private def c735 : Cl := [(68, true)]
private def c736 : Cl := [(40, true)]
private def c737 : Cl := [(8, false), (56, true), (12, true)]
private def c738 : Cl := [(48, true), (64, true), (56, false)]
private def c742 : Cl := [(33, false), (49, false), (2, true), (52, false), (6, true), (4, false), (36, false)]
private def c743 : Cl := [(6, false), (77, true), (14, true)]
private def c754 : Cl := [(34, true), (50, false), (54, true)]
private def c755 : Cl := [(12, false), (29, true), (13, true)]
private def c756 : Cl := [(17, false), (49, false), (1, true), (50, false), (73, true), (75, true), (29, false), (74, true), (13, true)]
private def c760 : Cl := [(25, true), (57, true), (29, false)]
private def c761 : Cl := [(13, true), (17, false), (49, false), (1, true), (50, false), (66, false), (9, false), (65, false), (25, true), (12, false)]
private def c762 : Cl := [(57, false), (45, false), (10, true), (60, false), (14, true), (8, false), (40, false)]
private def c765 : Cl := [(50, false), (66, false), (38, false), (46, false), (22, true), (30, true), (9, false), (13, false), (52, false), (68, false), (25, true), (57, false), (29, true), (45, false), (10, true), (14, true), (8, false), (40, false)]
private def c766 : Cl := [(73, false), (75, true), (29, true)]
private def c767 : Cl := [(58, false), (46, false), (26, true), (60, false), (30, true), (24, false), (40, false)]
private def c770 : Cl := [(24, false), (56, true), (28, true)]
private def c772 : Cl := [(34, false), (66, false), (42, false), (68, false), (26, true), (16, false), (32, false)]
private def c773 : Cl := [(50, false), (66, false), (38, false), (46, false), (9, true), (13, true), (54, false), (70, false), (26, true), (30, true), (25, false), (57, false), (29, false), (45, false), (10, true), (14, true), (8, false), (40, false)]
private def c774 : Cl := [(65, false), (41, false), (2, true), (68, false), (10, true), (0, false), (32, false)]
private def c775 : Cl := [(74, false), (75, true), (13, true)]
private def c776 : Cl := [(17, true), (49, false), (21, true), (1, false), (50, false), (4, false), (20, false)]
private def c777 : Cl := [(73, false), (45, false), (6, true), (76, false), (14, true), (4, false), (36, false)]
private def c778 : Cl := [(33, true), (49, false), (2, false), (52, false), (6, false), (4, false), (36, false)]
private def c779 : Cl := [(9, true), (13, true), (26, true), (30, true), (24, false), (40, false), (52, false), (68, false), (51, false), (67, false), (21, false), (29, false), (45, false), (6, true), (14, true), (4, false), (36, false), (49, false), (65, false), (50, false), (66, false), (38, false), (54, false), (70, false), (25, false), (10, true), (8, false), (28, false), (44, false)]
private def c780 : Cl := [(26, true), (60, true), (30, false)]
private def c781 : Cl := [(52, false), (68, false), (26, true), (9, true), (13, true), (24, false), (40, false), (51, false), (67, false), (21, false), (29, false), (45, false), (6, true), (14, true), (4, false), (36, false), (49, false), (65, false), (50, false), (66, false), (25, false), (10, true), (8, false), (28, false), (44, false), (20, false), (16, false), (32, false)]
private def c782 : Cl := [(26, false), (60, true), (30, true)]
private def c783 : Cl := [(22, false), (76, true), (30, true)]
private def c784 : Cl := [(34, true), (66, false), (42, true), (68, false), (26, false), (16, false), (32, false)]
private def c785 : Cl := [(34, false), (50, false), (18, true), (52, false), (22, true), (20, false), (36, false)]
private def c786 : Cl := [(49, false), (65, false), (37, false), (45, false), (41, false), (6, true), (14, true), (10, true), (22, false), (30, true), (26, false)]
private def c787 : Cl := [(25, false), (29, false), (9, true), (13, true), (50, false), (66, false), (49, false), (65, false), (38, true), (46, true), (22, false), (76, false), (30, false), (45, false), (6, true), (14, true), (4, false), (36, false)]
private def c788 : Cl := [(21, false), (29, false), (13, true), (50, false), (66, false), (49, false), (65, false), (45, false), (10, true), (14, true), (8, false), (40, false), (52, false), (68, false), (25, false), (9, true), (4, false), (36, false), (28, false), (44, false), (20, false), (16, false), (32, false), (24, false), (51, false), (67, false), (0, false)]
private def c789 : Cl := [(0, false), (32, false), (2, false), (65, false), (68, false), (10, false), (8, false), (40, false)]
private def c790 : Cl := [(10, false), (14, true), (52, false), (68, false), (49, false), (4, false), (36, false), (0, false), (32, false), (65, false), (8, false), (40, false)]
private def c792 : Cl := [(17, true), (65, false), (25, true), (66, false), (9, false), (0, false), (16, false)]
private def c797 : Cl := [(30, false), (52, false), (50, false), (68, false), (16, false), (32, false), (26, true), (66, false), (24, false), (40, false)]
private def c798 : Cl := [(13, true), (49, false), (50, false), (66, false), (65, false), (25, true), (12, false), (0, false), (16, false), (8, false), (24, false)]
private def c800 : Cl := [(28, false), (46, true), (30, true)]
private def c801 : Cl := [(6, true), (76, true), (14, false)]
private def c802 : Cl := [(10, true), (14, false), (52, false), (68, false), (49, false), (4, false), (36, false), (0, false), (32, false), (65, false), (8, false), (40, false)]
private def c803 : Cl := [(21, false), (29, false), (51, false), (67, false), (49, false), (65, false), (41, true), (45, true), (10, false), (60, false), (14, false), (9, true), (13, true), (46, false), (26, true), (30, true), (24, false), (40, false)]
private def c804 : Cl := [(25, false), (29, false), (9, true), (13, true), (50, false), (66, false), (49, false), (65, false), (38, false), (46, false), (37, true), (45, true), (6, false), (14, false), (54, false), (70, false), (52, false), (68, false), (60, true), (26, true), (30, true)]
private def c805 : Cl := [(17, false), (65, false), (25, false), (66, false), (9, true), (0, false), (16, false)]
private def c807 : Cl := [(52, false), (20, false), (36, false), (25, false), (29, false), (9, true), (13, true), (50, false), (66, false), (49, false), (65, false), (46, false), (37, true), (45, true), (6, false), (14, false), (68, false), (26, true), (30, true), (16, false), (32, false), (21, false), (51, false), (67, false), (41, true), (10, false), (24, false), (40, false)]
private def c808 : Cl := [(50, false), (52, false), (20, false), (36, false), (30, true), (68, false), (16, false), (32, false), (66, false), (24, false), (40, false), (25, false), (29, false), (9, true), (13, true), (49, false), (65, false), (37, true), (6, false), (14, false), (21, false), (51, false), (67, false), (41, true), (10, false), (12, false), (28, false)]
private def c809 : Cl := [(25, false), (29, false), (9, true), (13, true), (50, false), (66, false), (49, false), (65, false), (38, true), (46, true), (37, true), (45, true), (22, false), (76, false), (30, false), (6, false), (14, false)]
private def c810 : Cl := [(21, false), (29, false), (13, true), (50, false), (66, false), (49, false), (65, false), (42, true), (46, true), (41, true), (45, true), (26, false), (30, false), (10, false), (14, false), (52, false), (68, false), (25, false), (9, true), (38, true), (37, true), (22, false), (6, false)]
private def c811 : Cl := [(40, false), (56, true), (44, true)]
private def c812 : Cl := [(50, false), (4, false), (20, false), (13, true), (66, false), (49, false), (65, false), (45, false), (10, true), (14, true), (8, false), (40, false), (52, false), (68, false), (36, false), (28, false), (44, false), (16, false), (32, false), (24, false), (0, false), (12, false)]
private def c813 : Cl := [(17, false), (49, false), (1, true), (50, false), (5, true), (4, false), (20, false)]
private def c814 : Cl := [(46, false), (26, true), (30, true), (24, false), (40, false), (52, false), (68, false), (50, false), (66, false), (5, false), (13, false), (45, false), (6, true), (14, true), (4, false), (36, false), (51, false), (67, false), (49, false), (65, false), (25, true), (29, true), (9, false), (10, true), (8, false), (20, false), (16, false), (32, false)]
private def c815 : Cl := [(50, false), (52, false), (20, false), (36, false), (16, false), (32, false), (49, false), (65, false), (37, false), (45, false), (41, false), (6, true), (14, true), (10, true), (30, true), (26, false), (66, false), (68, false), (24, false), (40, false)]
private def c817 : Cl := [(9, true), (58, true), (13, false)]
private def c818 : Cl := [(13, false), (50, false), (66, false), (4, false), (20, false), (49, false), (0, false), (16, false), (65, false), (25, false), (8, false), (24, false)]
private def c819 : Cl := [(50, false), (52, false), (20, false), (36, false), (16, false), (32, false), (49, false), (65, false), (37, false), (45, false), (41, false), (6, true), (14, true), (10, true), (30, true), (66, false), (68, false), (24, false), (40, false), (5, false), (13, false), (4, false), (51, false), (67, false), (25, true), (29, true), (9, false), (8, false), (28, false), (44, false)]
private def c820 : Cl := [(5, false), (13, false), (51, false), (67, false), (50, false), (66, false), (42, true), (46, true), (26, false), (60, false), (30, false), (25, true), (29, true), (45, false), (10, true), (14, true), (8, false), (40, false)]
private def c821 : Cl := [(50, false), (66, false), (14, true), (4, false), (36, false), (52, false), (68, false), (8, false), (40, false), (20, false), (16, false), (32, false), (24, false), (28, false), (44, false), (49, false), (65, false), (0, false), (12, false)]
private def c822 : Cl := [(20, false), (36, false), (13, true), (50, false), (66, false), (49, false), (65, false), (41, true), (45, true), (10, false), (14, false), (52, false), (68, false), (37, true), (6, false), (16, false), (32, false), (24, false), (40, false), (28, false), (44, false), (12, false), (4, false), (0, false), (8, false)]
private def c823 : Cl := [(25, true), (29, true), (9, false), (13, false), (50, false), (66, false), (49, false), (65, false), (38, false), (46, false), (37, true), (45, true), (6, false), (14, false), (54, false), (70, false), (52, false), (68, false), (60, true), (26, true), (30, true)]
private def c824 : Cl := [(5, false), (13, false), (29, true), (50, false), (66, false), (49, false), (65, false), (46, false), (41, true), (45, true), (26, true), (30, true), (10, false), (14, false), (25, true), (9, false), (37, true), (6, false), (52, false), (68, false), (20, false), (36, false), (16, false), (32, false), (24, false), (40, false)]
private def c825 : Cl := [(50, false), (52, false), (20, false), (36, false), (30, true), (68, false), (16, false), (32, false), (66, false), (24, false), (40, false), (5, false), (13, false), (29, true), (49, false), (65, false), (41, true), (45, true), (10, false), (14, false), (25, true), (9, false), (37, true), (6, false), (28, false), (44, false)]
private def c826 : Cl := [(25, true), (29, true), (9, false), (13, false), (50, false), (66, false), (49, false), (65, false), (38, true), (46, true), (37, true), (45, true), (22, false), (76, false), (30, false), (6, false), (14, false)]
private def c827 : Cl := []

/-- A graph with the indicated valid five-cube flags cannot contain the normalized far biclique. -/
theorem impossible (v : Nat → Bool) (ha : around (slot v))
    (hr : rootType (slot v)) (hf : cross (slot v)) : False := by
  have h2 : Holds v c2 :=
    face_rule v 0 16 17 1 true true false false
      (face_at v ha ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 0 16 17 1 (by decide +kernel) (by decide +kernel)) (by decide)
  have h8 : Holds v c8 :=
    face_rule v 0 16 17 1 true true true true
      (face_at v ha ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 0 16 17 1 (by decide +kernel) (by decide +kernel)) (by decide)
  have h20 : Holds v c20 :=
    face_rule v 4 20 21 5 true true false false
      (face_at v ha ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 4 20 21 5 (by decide +kernel) (by decide +kernel)) (by decide)
  have h26 : Holds v c26 :=
    face_rule v 4 20 21 5 true true true true
      (face_at v ha ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 4 20 21 5 (by decide +kernel) (by decide +kernel)) (by decide)
  have h38 : Holds v c38 :=
    face_rule v 8 24 25 9 true true false false
      (face_at v ha ⟨16, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 8 24 25 9 (by decide +kernel) (by decide +kernel)) (by decide)
  have h44 : Holds v c44 :=
    face_rule v 8 24 25 9 true true true true
      (face_at v ha ⟨16, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 8 24 25 9 (by decide +kernel) (by decide +kernel)) (by decide)
  have h54 : Holds v c54 :=
    face_rule v 12 28 29 13 true false false false
      (face_at v ha ⟨24, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 12 28 29 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h56 : Holds v c56 :=
    face_rule v 12 28 29 13 true true false false
      (face_at v ha ⟨24, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 12 28 29 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h62 : Holds v c62 :=
    face_rule v 12 28 29 13 true true true true
      (face_at v ha ⟨24, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 12 28 29 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h74 : Holds v c74 :=
    face_rule v 0 32 33 2 true true false false
      (face_at v ha ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 0 32 33 2 (by decide +kernel) (by decide +kernel)) (by decide)
  have h80 : Holds v c80 :=
    face_rule v 0 32 33 2 true true true true
      (face_at v ha ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 0 32 33 2 (by decide +kernel) (by decide +kernel)) (by decide)
  have h92 : Holds v c92 :=
    face_rule v 4 36 37 6 true true false false
      (face_at v ha ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 4 36 37 6 (by decide +kernel) (by decide +kernel)) (by decide)
  have h98 : Holds v c98 :=
    face_rule v 4 36 37 6 true true true true
      (face_at v ha ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 4 36 37 6 (by decide +kernel) (by decide +kernel)) (by decide)
  have h110 : Holds v c110 :=
    face_rule v 8 40 41 10 true true false false
      (face_at v ha ⟨16, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 8 40 41 10 (by decide +kernel) (by decide +kernel)) (by decide)
  have h116 : Holds v c116 :=
    face_rule v 8 40 41 10 true true true true
      (face_at v ha ⟨16, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 8 40 41 10 (by decide +kernel) (by decide +kernel)) (by decide)
  have h128 : Holds v c128 :=
    face_rule v 12 44 45 14 true true false false
      (face_at v ha ⟨24, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 12 44 45 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h134 : Holds v c134 :=
    face_rule v 12 44 45 14 true true true true
      (face_at v ha ⟨24, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 12 44 45 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h154 : Holds v c154 :=
    face_rule v 1 50 51 5 false true false false
      (face_at v ha ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 1 50 51 5 (by decide +kernel) (by decide +kernel)) (by decide)
  have h155 : Holds v c155 :=
    face_rule v 1 50 51 5 true true false false
      (face_at v ha ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 1 50 51 5 (by decide +kernel) (by decide +kernel)) (by decide)
  have h159 : Holds v c159 :=
    face_rule v 1 50 51 5 false true false true
      (face_at v ha ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 1 50 51 5 (by decide +kernel) (by decide +kernel)) (by decide)
  have h161 : Holds v c161 :=
    face_rule v 1 50 51 5 true true true true
      (face_at v ha ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 1 50 51 5 (by decide +kernel) (by decide +kernel)) (by decide)
  have h163 : Holds v c163 :=
    face_rule v 2 52 53 6 false true false false
      (face_at v ha ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 2 52 53 6 (by decide +kernel) (by decide +kernel)) (by decide)
  have h164 : Holds v c164 :=
    face_rule v 2 52 53 6 true true false false
      (face_at v ha ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 2 52 53 6 (by decide +kernel) (by decide +kernel)) (by decide)
  have h168 : Holds v c168 :=
    face_rule v 2 52 53 6 false true false true
      (face_at v ha ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 2 52 53 6 (by decide +kernel) (by decide +kernel)) (by decide)
  have h170 : Holds v c170 :=
    face_rule v 2 52 53 6 true true true true
      (face_at v ha ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 2 52 53 6 (by decide +kernel) (by decide +kernel)) (by decide)
  have h180 : Holds v c180 :=
    face_rule v 8 56 57 12 true false false false
      (face_at v ha ⟨16, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 8 56 57 12 (by decide +kernel) (by decide +kernel)) (by decide)
  have h184 : Holds v c184 :=
    face_rule v 8 56 57 12 true false true false
      (face_at v ha ⟨16, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 8 56 57 12 (by decide +kernel) (by decide +kernel)) (by decide)
  have h190 : Holds v c190 :=
    face_rule v 9 58 59 13 false true false false
      (face_at v ha ⟨18, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 9 58 59 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h192 : Holds v c192 :=
    face_rule v 9 58 59 13 false false true false
      (face_at v ha ⟨18, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 9 58 59 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h193 : Holds v c193 :=
    face_rule v 9 58 59 13 true false true false
      (face_at v ha ⟨18, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 9 58 59 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h194 : Holds v c194 :=
    face_rule v 9 58 59 13 false false false true
      (face_at v ha ⟨18, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 9 58 59 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h196 : Holds v c196 :=
    face_rule v 9 58 59 13 false false true true
      (face_at v ha ⟨18, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 9 58 59 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h197 : Holds v c197 :=
    face_rule v 9 58 59 13 true true true true
      (face_at v ha ⟨18, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 9 58 59 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h198 : Holds v c198 :=
    face_rule v 10 60 61 14 true false false false
      (face_at v ha ⟨20, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 10 60 61 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h199 : Holds v c199 :=
    face_rule v 10 60 61 14 false true false false
      (face_at v ha ⟨20, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 10 60 61 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h203 : Holds v c203 :=
    face_rule v 10 60 61 14 false false false true
      (face_at v ha ⟨20, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 10 60 61 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h206 : Holds v c206 :=
    face_rule v 10 60 61 14 true true true true
      (face_at v ha ⟨20, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 10 60 61 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h226 : Holds v c226 :=
    face_rule v 1 66 67 9 false true false false
      (face_at v ha ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 1 66 67 9 (by decide +kernel) (by decide +kernel)) (by decide)
  have h227 : Holds v c227 :=
    face_rule v 1 66 67 9 true true false false
      (face_at v ha ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 1 66 67 9 (by decide +kernel) (by decide +kernel)) (by decide)
  have h231 : Holds v c231 :=
    face_rule v 1 66 67 9 false true false true
      (face_at v ha ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 1 66 67 9 (by decide +kernel) (by decide +kernel)) (by decide)
  have h233 : Holds v c233 :=
    face_rule v 1 66 67 9 true true true true
      (face_at v ha ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 1 66 67 9 (by decide +kernel) (by decide +kernel)) (by decide)
  have h235 : Holds v c235 :=
    face_rule v 2 68 69 10 false true false false
      (face_at v ha ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 2 68 69 10 (by decide +kernel) (by decide +kernel)) (by decide)
  have h236 : Holds v c236 :=
    face_rule v 2 68 69 10 true true false false
      (face_at v ha ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 2 68 69 10 (by decide +kernel) (by decide +kernel)) (by decide)
  have h240 : Holds v c240 :=
    face_rule v 2 68 69 10 false true false true
      (face_at v ha ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 2 68 69 10 (by decide +kernel) (by decide +kernel)) (by decide)
  have h242 : Holds v c242 :=
    face_rule v 2 68 69 10 true true true true
      (face_at v ha ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 2 68 69 10 (by decide +kernel) (by decide +kernel)) (by decide)
  have h261 : Holds v c261 :=
    face_rule v 5 74 75 13 true false false false
      (face_at v ha ⟨10, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 5 74 75 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h262 : Holds v c262 :=
    face_rule v 5 74 75 13 false true false false
      (face_at v ha ⟨10, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 5 74 75 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h263 : Holds v c263 :=
    face_rule v 5 74 75 13 true true false false
      (face_at v ha ⟨10, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 5 74 75 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h264 : Holds v c264 :=
    face_rule v 5 74 75 13 false false true false
      (face_at v ha ⟨10, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 5 74 75 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h265 : Holds v c265 :=
    face_rule v 5 74 75 13 true false true false
      (face_at v ha ⟨10, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 5 74 75 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h266 : Holds v c266 :=
    face_rule v 5 74 75 13 false false false true
      (face_at v ha ⟨10, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 5 74 75 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h268 : Holds v c268 :=
    face_rule v 5 74 75 13 false false true true
      (face_at v ha ⟨10, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 5 74 75 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h269 : Holds v c269 :=
    face_rule v 5 74 75 13 true true true true
      (face_at v ha ⟨10, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 5 74 75 13 (by decide +kernel) (by decide +kernel)) (by decide)
  have h270 : Holds v c270 :=
    face_rule v 6 76 77 14 true false false false
      (face_at v ha ⟨12, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 6 76 77 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h271 : Holds v c271 :=
    face_rule v 6 76 77 14 false true false false
      (face_at v ha ⟨12, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 6 76 77 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h272 : Holds v c272 :=
    face_rule v 6 76 77 14 true true false false
      (face_at v ha ⟨12, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 6 76 77 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h274 : Holds v c274 :=
    face_rule v 6 76 77 14 true false true false
      (face_at v ha ⟨12, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 6 76 77 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h275 : Holds v c275 :=
    face_rule v 6 76 77 14 false false false true
      (face_at v ha ⟨12, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 6 76 77 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h276 : Holds v c276 :=
    face_rule v 6 76 77 14 false true false true
      (face_at v ha ⟨12, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 6 76 77 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h277 : Holds v c277 :=
    face_rule v 6 76 77 14 false false true true
      (face_at v ha ⟨12, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 6 76 77 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h278 : Holds v c278 :=
    face_rule v 6 76 77 14 true true true true
      (face_at v ha ⟨12, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ 6 76 77 14 (by decide +kernel) (by decide +kernel)) (by decide)
  have h290 : Holds v c290 :=
    face_rule v 16 32 34 18 true true false false
      (face_at v ha ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 16 32 34 18 (by decide +kernel) (by decide +kernel)) (by decide)
  have h296 : Holds v c296 :=
    face_rule v 16 32 34 18 true true true true
      (face_at v ha ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 16 32 34 18 (by decide +kernel) (by decide +kernel)) (by decide)
  have h308 : Holds v c308 :=
    face_rule v 20 36 38 22 true true false false
      (face_at v ha ⟨8, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 20 36 38 22 (by decide +kernel) (by decide +kernel)) (by decide)
  have h314 : Holds v c314 :=
    face_rule v 20 36 38 22 true true true true
      (face_at v ha ⟨8, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 20 36 38 22 (by decide +kernel) (by decide +kernel)) (by decide)
  have h326 : Holds v c326 :=
    face_rule v 24 40 42 26 true true false false
      (face_at v ha ⟨16, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 24 40 42 26 (by decide +kernel) (by decide +kernel)) (by decide)
  have h332 : Holds v c332 :=
    face_rule v 24 40 42 26 true true true true
      (face_at v ha ⟨16, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 24 40 42 26 (by decide +kernel) (by decide +kernel)) (by decide)
  have h342 : Holds v c342 :=
    face_rule v 28 44 46 30 true false false false
      (face_at v ha ⟨24, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 28 44 46 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h344 : Holds v c344 :=
    face_rule v 28 44 46 30 true true false false
      (face_at v ha ⟨24, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 28 44 46 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h346 : Holds v c346 :=
    face_rule v 28 44 46 30 true false true false
      (face_at v ha ⟨24, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 28 44 46 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h350 : Holds v c350 :=
    face_rule v 28 44 46 30 true true true true
      (face_at v ha ⟨24, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 28 44 46 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h370 : Holds v c370 :=
    face_rule v 17 49 51 21 false true false false
      (face_at v ha ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 17 49 51 21 (by decide +kernel) (by decide +kernel)) (by decide)
  have h377 : Holds v c377 :=
    face_rule v 17 49 51 21 true true true true
      (face_at v ha ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 17 49 51 21 (by decide +kernel) (by decide +kernel)) (by decide)
  have h379 : Holds v c379 :=
    face_rule v 18 52 54 22 false true false false
      (face_at v ha ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 18 52 54 22 (by decide +kernel) (by decide +kernel)) (by decide)
  have h386 : Holds v c386 :=
    face_rule v 18 52 54 22 true true true true
      (face_at v ha ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 18 52 54 22 (by decide +kernel) (by decide +kernel)) (by decide)
  have h396 : Holds v c396 :=
    face_rule v 24 56 58 28 true false false false
      (face_at v ha ⟨16, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 24 56 58 28 (by decide +kernel) (by decide +kernel)) (by decide)
  have h400 : Holds v c400 :=
    face_rule v 24 56 58 28 true false true false
      (face_at v ha ⟨16, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 24 56 58 28 (by decide +kernel) (by decide +kernel)) (by decide)
  have h406 : Holds v c406 :=
    face_rule v 25 57 59 29 false true false false
      (face_at v ha ⟨17, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 25 57 59 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h408 : Holds v c408 :=
    face_rule v 25 57 59 29 false false true false
      (face_at v ha ⟨17, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 25 57 59 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h410 : Holds v c410 :=
    face_rule v 25 57 59 29 false false false true
      (face_at v ha ⟨17, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 25 57 59 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h411 : Holds v c411 :=
    face_rule v 25 57 59 29 false true false true
      (face_at v ha ⟨17, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 25 57 59 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h412 : Holds v c412 :=
    face_rule v 25 57 59 29 false false true true
      (face_at v ha ⟨17, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 25 57 59 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h413 : Holds v c413 :=
    face_rule v 25 57 59 29 true true true true
      (face_at v ha ⟨17, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 25 57 59 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h414 : Holds v c414 :=
    face_rule v 26 60 62 30 true false false false
      (face_at v ha ⟨20, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 26 60 62 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h415 : Holds v c415 :=
    face_rule v 26 60 62 30 false true false false
      (face_at v ha ⟨20, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 26 60 62 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h417 : Holds v c417 :=
    face_rule v 26 60 62 30 false false true false
      (face_at v ha ⟨20, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 26 60 62 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h418 : Holds v c418 :=
    face_rule v 26 60 62 30 true false true false
      (face_at v ha ⟨20, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 26 60 62 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h419 : Holds v c419 :=
    face_rule v 26 60 62 30 false false false true
      (face_at v ha ⟨20, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 26 60 62 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h420 : Holds v c420 :=
    face_rule v 26 60 62 30 false true false true
      (face_at v ha ⟨20, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 26 60 62 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h421 : Holds v c421 :=
    face_rule v 26 60 62 30 false false true true
      (face_at v ha ⟨20, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 26 60 62 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h422 : Holds v c422 :=
    face_rule v 26 60 62 30 true true true true
      (face_at v ha ⟨20, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 26 60 62 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h442 : Holds v c442 :=
    face_rule v 17 65 67 25 false true false false
      (face_at v ha ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 17 65 67 25 (by decide +kernel) (by decide +kernel)) (by decide)
  have h449 : Holds v c449 :=
    face_rule v 17 65 67 25 true true true true
      (face_at v ha ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 17 65 67 25 (by decide +kernel) (by decide +kernel)) (by decide)
  have h451 : Holds v c451 :=
    face_rule v 18 68 70 26 false true false false
      (face_at v ha ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 18 68 70 26 (by decide +kernel) (by decide +kernel)) (by decide)
  have h452 : Holds v c452 :=
    face_rule v 18 68 70 26 true true false false
      (face_at v ha ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 18 68 70 26 (by decide +kernel) (by decide +kernel)) (by decide)
  have h458 : Holds v c458 :=
    face_rule v 18 68 70 26 true true true true
      (face_at v ha ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 18 68 70 26 (by decide +kernel) (by decide +kernel)) (by decide)
  have h478 : Holds v c478 :=
    face_rule v 21 73 75 29 false true false false
      (face_at v ha ⟨9, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 21 73 75 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h479 : Holds v c479 :=
    face_rule v 21 73 75 29 true true false false
      (face_at v ha ⟨9, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 21 73 75 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h480 : Holds v c480 :=
    face_rule v 21 73 75 29 false false true false
      (face_at v ha ⟨9, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 21 73 75 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h482 : Holds v c482 :=
    face_rule v 21 73 75 29 false false false true
      (face_at v ha ⟨9, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 21 73 75 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h485 : Holds v c485 :=
    face_rule v 21 73 75 29 true true true true
      (face_at v ha ⟨9, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 21 73 75 29 (by decide +kernel) (by decide +kernel)) (by decide)
  have h486 : Holds v c486 :=
    face_rule v 22 76 78 30 true false false false
      (face_at v ha ⟨12, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 22 76 78 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h487 : Holds v c487 :=
    face_rule v 22 76 78 30 false true false false
      (face_at v ha ⟨12, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 22 76 78 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h490 : Holds v c490 :=
    face_rule v 22 76 78 30 true false true false
      (face_at v ha ⟨12, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 22 76 78 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h491 : Holds v c491 :=
    face_rule v 22 76 78 30 false false false true
      (face_at v ha ⟨12, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 22 76 78 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h493 : Holds v c493 :=
    face_rule v 22 76 78 30 false false true true
      (face_at v ha ⟨12, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 22 76 78 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h494 : Holds v c494 :=
    face_rule v 22 76 78 30 true true true true
      (face_at v ha ⟨12, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ 22 76 78 30 (by decide +kernel) (by decide +kernel)) (by decide)
  have h514 : Holds v c514 :=
    face_rule v 33 49 53 37 false true false false
      (face_at v ha ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 33 49 53 37 (by decide +kernel) (by decide +kernel)) (by decide)
  have h521 : Holds v c521 :=
    face_rule v 33 49 53 37 true true true true
      (face_at v ha ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 33 49 53 37 (by decide +kernel) (by decide +kernel)) (by decide)
  have h523 : Holds v c523 :=
    face_rule v 34 50 54 38 false true false false
      (face_at v ha ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 34 50 54 38 (by decide +kernel) (by decide +kernel)) (by decide)
  have h528 : Holds v c528 :=
    face_rule v 34 50 54 38 false true false true
      (face_at v ha ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 34 50 54 38 (by decide +kernel) (by decide +kernel)) (by decide)
  have h530 : Holds v c530 :=
    face_rule v 34 50 54 38 true true true true
      (face_at v ha ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 34 50 54 38 (by decide +kernel) (by decide +kernel)) (by decide)
  have h540 : Holds v c540 :=
    face_rule v 40 56 60 44 true false false false
      (face_at v ha ⟨16, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 40 56 60 44 (by decide +kernel) (by decide +kernel)) (by decide)
  have h544 : Holds v c544 :=
    face_rule v 40 56 60 44 true false true false
      (face_at v ha ⟨16, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 40 56 60 44 (by decide +kernel) (by decide +kernel)) (by decide)
  have h550 : Holds v c550 :=
    face_rule v 41 57 61 45 false true false false
      (face_at v ha ⟨17, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 41 57 61 45 (by decide +kernel) (by decide +kernel)) (by decide)
  have h557 : Holds v c557 :=
    face_rule v 41 57 61 45 true true true true
      (face_at v ha ⟨17, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 41 57 61 45 (by decide +kernel) (by decide +kernel)) (by decide)
  have h559 : Holds v c559 :=
    face_rule v 42 58 62 46 false true false false
      (face_at v ha ⟨18, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 42 58 62 46 (by decide +kernel) (by decide +kernel)) (by decide)
  have h566 : Holds v c566 :=
    face_rule v 42 58 62 46 true true true true
      (face_at v ha ⟨18, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 42 58 62 46 (by decide +kernel) (by decide +kernel)) (by decide)
  have h586 : Holds v c586 :=
    face_rule v 33 65 69 41 false true false false
      (face_at v ha ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ 33 65 69 41 (by decide +kernel) (by decide +kernel)) (by decide)
  have h593 : Holds v c593 :=
    face_rule v 33 65 69 41 true true true true
      (face_at v ha ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ 33 65 69 41 (by decide +kernel) (by decide +kernel)) (by decide)
  have h595 : Holds v c595 :=
    face_rule v 34 66 70 42 false true false false
      (face_at v ha ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ 34 66 70 42 (by decide +kernel) (by decide +kernel)) (by decide)
  have h602 : Holds v c602 :=
    face_rule v 34 66 70 42 true true true true
      (face_at v ha ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ 34 66 70 42 (by decide +kernel) (by decide +kernel)) (by decide)
  have h622 : Holds v c622 :=
    face_rule v 37 73 77 45 false true false false
      (face_at v ha ⟨9, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ 37 73 77 45 (by decide +kernel) (by decide +kernel)) (by decide)
  have h629 : Holds v c629 :=
    face_rule v 37 73 77 45 true true true true
      (face_at v ha ⟨9, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ 37 73 77 45 (by decide +kernel) (by decide +kernel)) (by decide)
  have h631 : Holds v c631 :=
    face_rule v 38 74 78 46 false true false false
      (face_at v ha ⟨10, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ 38 74 78 46 (by decide +kernel) (by decide +kernel)) (by decide)
  have h638 : Holds v c638 :=
    face_rule v 38 74 78 46 true true true true
      (face_at v ha ⟨10, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ 38 74 78 46 (by decide +kernel) (by decide +kernel)) (by decide)
  have h653 : Holds v c653 :=
    face_rule v 48 64 72 56 false false false true
      (face_at v ha ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 48 64 72 56 (by decide +kernel) (by decide +kernel)) (by decide)
  have h655 : Holds v c655 :=
    face_rule v 48 64 72 56 false false true true
      (face_at v ha ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 48 64 72 56 (by decide +kernel) (by decide +kernel)) (by decide)
  have h659 : Holds v c659 :=
    face_rule v 49 65 73 57 true true false false
      (face_at v ha ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 49 65 73 57 (by decide +kernel) (by decide +kernel)) (by decide)
  have h665 : Holds v c665 :=
    face_rule v 49 65 73 57 true true true true
      (face_at v ha ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 49 65 73 57 (by decide +kernel) (by decide +kernel)) (by decide)
  have h668 : Holds v c668 :=
    face_rule v 50 66 74 58 true true false false
      (face_at v ha ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 50 66 74 58 (by decide +kernel) (by decide +kernel)) (by decide)
  have h674 : Holds v c674 :=
    face_rule v 50 66 74 58 true true true true
      (face_at v ha ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 50 66 74 58 (by decide +kernel) (by decide +kernel)) (by decide)
  have h677 : Holds v c677 :=
    face_rule v 51 67 75 59 true true false false
      (face_at v ha ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 51 67 75 59 (by decide +kernel) (by decide +kernel)) (by decide)
  have h686 : Holds v c686 :=
    face_rule v 52 68 76 60 true true false false
      (face_at v ha ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 52 68 76 60 (by decide +kernel) (by decide +kernel)) (by decide)
  have h692 : Holds v c692 :=
    face_rule v 52 68 76 60 true true true true
      (face_at v ha ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 52 68 76 60 (by decide +kernel) (by decide +kernel)) (by decide)
  have h701 : Holds v c701 :=
    face_rule v 53 69 77 61 true true true true
      (face_at v ha ⟨5, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 53 69 77 61 (by decide +kernel) (by decide +kernel)) (by decide)
  have h704 : Holds v c704 :=
    face_rule v 54 70 78 62 true true false false
      (face_at v ha ⟨6, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 54 70 78 62 (by decide +kernel) (by decide +kernel)) (by decide)
  have h710 : Holds v c710 :=
    face_rule v 54 70 78 62 true true true true
      (face_at v ha ⟨6, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 54 70 78 62 (by decide +kernel) (by decide +kernel)) (by decide)
  have h720 : Holds v c720 :=
    unit_rule v 0 true (root_at v hr ⟨0, by decide⟩ 0 true (by decide +kernel))
  have h721 : Holds v c721 :=
    unit_rule v 16 true (root_at v hr ⟨1, by decide⟩ 16 true (by decide +kernel))
  have h722 : Holds v c722 :=
    unit_rule v 32 true (root_at v hr ⟨2, by decide⟩ 32 true (by decide +kernel))
  have h723 : Holds v c723 :=
    unit_rule v 48 false (root_at v hr ⟨3, by decide⟩ 48 false (by decide +kernel))
  have h724 : Holds v c724 :=
    unit_rule v 64 false (root_at v hr ⟨4, by decide⟩ 64 false (by decide +kernel))
  have h725 : Holds v c725 :=
    unit_rule v 49 true (cross_at v hf ⟨0, by decide⟩ ⟨0, by decide⟩ 49 4 (by decide +kernel)).1
  have h726 : Holds v c726 :=
    unit_rule v 4 true (cross_at v hf ⟨0, by decide⟩ ⟨0, by decide⟩ 49 4 (by decide +kernel)).2
  have h727 : Holds v c727 :=
    unit_rule v 65 true (cross_at v hf ⟨0, by decide⟩ ⟨1, by decide⟩ 65 8 (by decide +kernel)).1
  have h728 : Holds v c728 :=
    unit_rule v 8 true (cross_at v hf ⟨0, by decide⟩ ⟨1, by decide⟩ 65 8 (by decide +kernel)).2
  have h729 : Holds v c729 :=
    unit_rule v 50 true (cross_at v hf ⟨1, by decide⟩ ⟨0, by decide⟩ 50 20 (by decide +kernel)).1
  have h730 : Holds v c730 :=
    unit_rule v 20 true (cross_at v hf ⟨1, by decide⟩ ⟨0, by decide⟩ 50 20 (by decide +kernel)).2
  have h731 : Holds v c731 :=
    unit_rule v 66 true (cross_at v hf ⟨1, by decide⟩ ⟨1, by decide⟩ 66 24 (by decide +kernel)).1
  have h732 : Holds v c732 :=
    unit_rule v 24 true (cross_at v hf ⟨1, by decide⟩ ⟨1, by decide⟩ 66 24 (by decide +kernel)).2
  have h733 : Holds v c733 :=
    unit_rule v 52 true (cross_at v hf ⟨2, by decide⟩ ⟨0, by decide⟩ 52 36 (by decide +kernel)).1
  have h734 : Holds v c734 :=
    unit_rule v 36 true (cross_at v hf ⟨2, by decide⟩ ⟨0, by decide⟩ 52 36 (by decide +kernel)).2
  have h735 : Holds v c735 :=
    unit_rule v 68 true (cross_at v hf ⟨2, by decide⟩ ⟨1, by decide⟩ 68 40 (by decide +kernel)).1
  have h736 : Holds v c736 :=
    unit_rule v 40 true (cross_at v hf ⟨2, by decide⟩ ⟨1, by decide⟩ 68 40 (by decide +kernel)).2
  have h737 : Holds v c737 :=
    entails v c737 [c180, c184] (by decide +kernel)
      ⟨h180, h184, trivial⟩
  have h738 : Holds v c738 :=
    entails v c738 [c653, c655] (by decide +kernel)
      ⟨h653, h655, trivial⟩
  have h742 : Holds v c742 :=
    entails v c742 [c92, c163, c521] (by decide +kernel)
      ⟨h92, h163, h521, trivial⟩
  have h743 : Holds v c743 :=
    entails v c743 [c270, c272] (by decide +kernel)
      ⟨h270, h272, trivial⟩
  have h754 : Holds v c754 :=
    entails v c754 [c523, c528] (by decide +kernel)
      ⟨h523, h528, trivial⟩
  have h755 : Holds v c755 :=
    entails v c755 [c54, c56] (by decide +kernel)
      ⟨h54, h56, trivial⟩
  have h756 : Holds v c756 :=
    entails v c756 [c261, c482, c154, c377] (by decide +kernel)
      ⟨h261, h482, h154, h377, trivial⟩
  have h760 : Holds v c760 :=
    entails v c760 [c410, c412] (by decide +kernel)
      ⟨h410, h412, trivial⟩
  have h761 : Holds v c761 :=
    entails v c761 [c755, c760, c411, c665, c193, c674, c756, c264, c265] (by decide +kernel)
      ⟨h755, h760, h411, h665, h193, h674, h756, h264, h265, trivial⟩
  have h762 : Holds v c762 :=
    entails v c762 [c110, c199, c557] (by decide +kernel)
      ⟨h110, h199, h557, trivial⟩
  have h765 : Holds v c765 :=
    entails v c765 [c406, c762, c197, c668, c686, c487, c638] (by decide +kernel)
      ⟨h406, h762, h197, h668, h686, h487, h638, trivial⟩
  have h766 : Holds v c766 :=
    entails v c766 [c478, c479] (by decide +kernel)
      ⟨h478, h479, trivial⟩
  have h767 : Holds v c767 :=
    entails v c767 [c326, c415, c566] (by decide +kernel)
      ⟨h326, h415, h566, trivial⟩
  have h770 : Holds v c770 :=
    entails v c770 [c396, c400] (by decide +kernel)
      ⟨h396, h400, trivial⟩
  have h772 : Holds v c772 :=
    entails v c772 [c296, c451, c602] (by decide +kernel)
      ⟨h296, h451, h602, trivial⟩
  have h773 : Holds v c773 :=
    entails v c773 [c413, c762, c190, c417, c668, c704, c638] (by decide +kernel)
      ⟨h413, h762, h190, h417, h668, h704, h638, trivial⟩
  have h774 : Holds v c774 :=
    entails v c774 [c74, c235, c593] (by decide +kernel)
      ⟨h74, h235, h593, trivial⟩
  have h775 : Holds v c775 :=
    entails v c775 [c262, c263] (by decide +kernel)
      ⟨h262, h263, trivial⟩
  have h776 : Holds v c776 :=
    entails v c776 [c20, c161, c370] (by decide +kernel)
      ⟨h20, h161, h370, trivial⟩
  have h777 : Holds v c777 :=
    entails v c777 [c92, c271, c629] (by decide +kernel)
      ⟨h92, h271, h629, trivial⟩
  have h778 : Holds v c778 :=
    entails v c778 [c98, c170, c514] (by decide +kernel)
      ⟨h98, h170, h514, trivial⟩
  have h779 : Holds v c779 :=
    entails v c779 [c344, c773, c659, c777, c485, c677, c686, c767, c192] (by decide +kernel)
      ⟨h344, h773, h659, h777, h485, h677, h686, h767, h192, trivial⟩
  have h780 : Holds v c780 :=
    entails v c780 [c419, c421] (by decide +kernel)
      ⟨h419, h421, trivial⟩
  have h781 : Holds v c781 :=
    entails v c781 [c326, c772, c290, c452, c754, c386, c308, c779, c780, c420, c692, c710, c491] (by decide +kernel)
      ⟨h326, h772, h290, h452, h754, h386, h308, h779, h780, h420, h692, h710, h491, trivial⟩
  have h782 : Holds v c782 :=
    entails v c782 [c414, c418] (by decide +kernel)
      ⟨h414, h418, trivial⟩
  have h783 : Holds v c783 :=
    entails v c783 [c486, c490] (by decide +kernel)
      ⟨h486, h490, trivial⟩
  have h784 : Holds v c784 :=
    entails v c784 [c290, c458, c595] (by decide +kernel)
      ⟨h290, h458, h595, trivial⟩
  have h785 : Holds v c785 :=
    entails v c785 [c308, c379, c530] (by decide +kernel)
      ⟨h308, h379, h530, trivial⟩
  have h786 : Holds v c786 :=
    entails v c786 [c782, c783, c199, c271, c557, c629, c659] (by decide +kernel)
      ⟨h782, h783, h199, h271, h557, h629, h659, trivial⟩
  have h787 : Holds v c787 :=
    entails v c787 [c92, c271, c494, c629, c631, c659, c668, c190, c413] (by decide +kernel)
      ⟨h92, h271, h494, h629, h631, h659, h668, h190, h413, trivial⟩
  have h788 : Holds v c788 :=
    entails v c788 [c110, c774, c80, c778, c781, c92, c332, c784, c296, c785, c786, c314, c350, c787, c686, c762, c422, c559, c659, c668, c775, c485] (by decide +kernel)
      ⟨h110, h774, h80, h778, h781, h92, h332, h784, h296, h785, h786, h314, h350, h787, h686, h762, h422, h559, h659, h668, h775, h485, trivial⟩
  have h789 : Holds v c789 :=
    entails v c789 [c80, c116, c242, c586] (by decide +kernel)
      ⟨h80, h116, h242, h586, trivial⟩
  have h790 : Holds v c790 :=
    entails v c790 [c789, c74, c240, c742, c743, c168, c274, c692, c701, c198] (by decide +kernel)
      ⟨h789, h74, h240, h742, h743, h168, h274, h692, h701, h198, trivial⟩
  have h792 : Holds v c792 :=
    entails v c792 [c2, c233, c442] (by decide +kernel)
      ⟨h2, h233, h442, trivial⟩
  have h797 : Holds v c797 :=
    entails v c797 [c326, c772, c780, c290, c692, c754, c386, c491, c493] (by decide +kernel)
      ⟨h326, h772, h780, h290, h692, h754, h386, h491, h493, trivial⟩
  have h798 : Holds v c798 :=
    entails v c798 [c38, c792, c8, c761] (by decide +kernel)
      ⟨h38, h792, h8, h761, trivial⟩
  have h800 : Holds v c800 :=
    entails v c800 [c342, c344] (by decide +kernel)
      ⟨h342, h344, trivial⟩
  have h801 : Holds v c801 :=
    entails v c801 [c275, c277] (by decide +kernel)
      ⟨h275, h277, trivial⟩
  have h802 : Holds v c802 :=
    entails v c802 [c110, c774, c80, c236, c778, c801, c164, c276, c692, c701, c203] (by decide +kernel)
      ⟨h110, h774, h80, h236, h778, h801, h164, h276, h692, h701, h203, trivial⟩
  have h803 : Holds v c803 :=
    entails v c803 [c206, c326, c415, c550, c566, c659, c192, c485, c677] (by decide +kernel)
      ⟨h206, h326, h415, h550, h566, h659, h192, h485, h677, trivial⟩
  have h804 : Holds v c804 :=
    entails v c804 [c417, c686, c704, c278, c622, c638, c659, c668, c190, c413] (by decide +kernel)
      ⟨h417, h686, h704, h278, h622, h638, h659, h668, h190, h413, trivial⟩
  have h805 : Holds v c805 :=
    entails v c805 [c8, c226, c449] (by decide +kernel)
      ⟨h8, h226, h449, trivial⟩
  have h807 : Holds v c807 :=
    entails v c807 [c326, c772, c803, c290, c452, c754, c804, c308, c386] (by decide +kernel)
      ⟨h326, h772, h803, h290, h452, h754, h804, h308, h386, trivial⟩
  have h808 : Holds v c808 :=
    entails v c808 [c800, c346, c134, c807, c332, c782, c784, c296, c692, c783, c785] (by decide +kernel)
      ⟨h800, h346, h134, h807, h332, h782, h784, h296, h692, h783, h785, trivial⟩
  have h809 : Holds v c809 :=
    entails v c809 [c278, c494, c622, c631, c659, c668, c190, c413] (by decide +kernel)
      ⟨h278, h494, h622, h631, h659, h668, h190, h413, trivial⟩
  have h810 : Holds v c810 :=
    entails v c810 [c809, c686, c206, c422, c550, c559, c659, c668, c775, c485] (by decide +kernel)
      ⟨h809, h686, h206, h422, h550, h559, h659, h668, h775, h485, trivial⟩
  have h811 : Holds v c811 :=
    entails v c811 [c540, c544] (by decide +kernel)
      ⟨h540, h544, trivial⟩
  have h812 : Holds v c812 :=
    entails v c812 [c56, c798, c44, c805, c2, c227, c776, c788, c26, c155] (by decide +kernel)
      ⟨h56, h798, h44, h805, h2, h227, h776, h788, h26, h155, trivial⟩
  have h813 : Holds v c813 :=
    entails v c813 [c20, c154, c377] (by decide +kernel)
      ⟨h20, h154, h377, trivial⟩
  have h814 : Holds v c814 :=
    entails v c814 [c326, c772, c290, c754, c386, c308, c765, c408, c659, c677, c777, c269, c668, c686, c767] (by decide +kernel)
      ⟨h326, h772, h290, h754, h386, h308, h765, h408, h659, h677, h777, h269, h668, h686, h767, trivial⟩
  have h815 : Holds v c815 :=
    entails v c815 [c332, c784, c786, c296, c308, c379, c530] (by decide +kernel)
      ⟨h332, h784, h786, h296, h308, h379, h530, trivial⟩
  have h817 : Holds v c817 :=
    entails v c817 [c194, c196] (by decide +kernel)
      ⟨h194, h196, trivial⟩
  have h818 : Holds v c818 :=
    entails v c818 [c44, c805, c817, c2, c674, c776, c26, c266, c268] (by decide +kernel)
      ⟨h44, h805, h817, h2, h674, h776, h26, h266, h268, trivial⟩
  have h819 : Holds v c819 :=
    entails v c819 [c344, c814, c815] (by decide +kernel)
      ⟨h344, h814, h815, trivial⟩
  have h820 : Holds v c820 :=
    entails v c820 [c110, c199, c422, c557, c559, c668, c725, c726, c727, c730, c26, c269, c478, c659] (by decide +kernel)
      ⟨h110, h199, h422, h557, h559, h668, h725, h726, h727, h730, h26, h269, h478, h659, trivial⟩
  have h821 : Holds v c821 :=
    entails v c821 [c128, c790, c812, c818, c38, c62, c110, c774, c792, c8, c80, c231, c778, c813, c26, c92, c159, c819, c350, c797, c332, c784, c820, c296, c686, c777, c785, c314, c480, c494, c631, c668, c677, c197] (by decide +kernel)
      ⟨h128, h790, h812, h818, h38, h62, h110, h774, h792, h8, h80, h231, h778, h813, h26, h92, h159, h819, h350, h797, h332, h784, h820, h296, h686, h777, h785, h314, h480, h494, h631, h668, h677, h197, trivial⟩
  have h822 : Holds v c822 :=
    entails v c822 [c56, c798, c44, c805, c2, c227, c776, c26, c155, c808, c350, c797, c332, c784, c296, c785, c810, c314] (by decide +kernel)
      ⟨h56, h798, h44, h805, h2, h227, h776, h26, h155, h808, h350, h797, h332, h784, h296, h785, h810, h314, trivial⟩
  have h823 : Holds v c823 :=
    entails v c823 [c417, c686, c704, c278, c622, c638, c659, c668, c197, c406] (by decide +kernel)
      ⟨h417, h686, h704, h278, h622, h638, h659, h668, h197, h406, trivial⟩
  have h824 : Holds v c824 :=
    entails v c824 [c326, c772, c290, c452, c754, c386, c308, c823, c206, c415, c550, c566, c659, c668, c766, c269] (by decide +kernel)
      ⟨h326, h772, h290, h452, h754, h386, h308, h823, h206, h415, h550, h566, h659, h668, h766, h269, trivial⟩
  have h825 : Holds v c825 :=
    entails v c825 [c344, c824, c332, c782, c784, c296, c692, c783, c785] (by decide +kernel)
      ⟨h344, h824, h332, h782, h784, h296, h692, h783, h785, trivial⟩
  have h826 : Holds v c826 :=
    entails v c826 [c278, c494, c622, c631, c659, c668, c197, c406] (by decide +kernel)
      ⟨h278, h494, h622, h631, h659, h668, h197, h406, trivial⟩
  have h827 : Holds v c827 :=
    entails v c827 [c720, c721, c722, c723, c724, c725, c726, c727, c728, c729, c730, c731, c732, c733, c734, c735, c736, c738, c770, c811, c737, c821, c134, c802, c116, c789, c74, c742, c98, c822, c62, c818, c38, c792, c8, c813, c825, c350, c797, c332, c784, c296, c785, c314, c826, c686, c206, c422, c550, c559, c659, c668, c766, c269] (by decide +kernel)
      ⟨h720, h721, h722, h723, h724, h725, h726, h727, h728, h729, h730, h731, h732, h733, h734, h735, h736, h738, h770, h811, h737, h821, h134, h802, h116, h789, h74, h742, h98, h822, h62, h818, h38, h792, h8, h813, h825, h350, h797, h332, h784, h296, h785, h314, h826, h686, h206, h422, h550, h559, h659, h668, h766, h269, trivial⟩
  simpa [Holds, c827] using h827

#print axioms impossible

end MathFleet.W58.FarCornerRup
