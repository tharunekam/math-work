module
prelude
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Tactics
@[expose] public section

namespace Erdos132.IntersectingLineRows

structure Row where
  k : Int
  t : Int
  c : Int

def edge (a b : Int) : Nat → Row
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨a*a,0,0⟩
  | 2 => ⟨(a-1)*(a-1),0,0⟩
  | 3 => ⟨0,1,0⟩
  | 4 => ⟨0,b*b,0⟩
  | 5 => ⟨0,(b-1)*(b-1),0⟩
  | 6 => ⟨1,1,-2⟩
  | 7 => ⟨a*a,1,-2*a⟩
  | 8 => ⟨1,b*b,-2*b⟩
  | _ => ⟨a*a,b*b,-2*a*b⟩

structure Collision where
  larger : Nat
  smaller : Nat
  delta : Row

def collision (i j : Nat) : Collision :=
  let r := edge 11 17 i
  let s := edge 11 17 j
  ⟨i,j,⟨r.k-s.k,r.t-s.t,r.c-s.c⟩⟩

def distinguishes (r s : Collision) : Bool :=
  let u := r.delta
  let v := s.delta
  (u.k*v.t != u.t*v.k || u.t*v.c != u.c*v.t || u.c*v.k != u.k*v.c) ||
  (r.larger < 3 && s.larger < 3) ||
  (3 ≤ r.smaller && r.larger < 6 && 3 ≤ s.smaller && s.larger < 6)

def p0 := collision 1 0
def p1 := collision 2 0
def p2 := collision 2 1
def p3 := collision 3 0
def p4 := collision 3 1
def p5 := collision 3 2
def p6 := collision 4 0
def p7 := collision 4 1
def p8 := collision 4 2
def p9 := collision 4 3
def p10 := collision 5 0
def p11 := collision 5 1
def p12 := collision 5 2
def p13 := collision 5 3
def p14 := collision 5 4
def p15 := collision 6 0
def p16 := collision 6 1
def p17 := collision 6 2
def p18 := collision 6 3
def p19 := collision 6 4
def p20 := collision 6 5
def p21 := collision 7 0
def p22 := collision 7 1
def p23 := collision 7 2
def p24 := collision 7 3
def p25 := collision 7 4
def p26 := collision 7 5
def p27 := collision 7 6
def p28 := collision 8 0
def p29 := collision 8 1
def p30 := collision 8 2
def p31 := collision 8 3
def p32 := collision 8 4
def p33 := collision 8 5
def p34 := collision 8 6
def p35 := collision 8 7
def p36 := collision 9 0
def p37 := collision 9 1
def p38 := collision 9 2
def p39 := collision 9 3
def p40 := collision 9 4
def p41 := collision 9 5
def p42 := collision 9 6
def p43 := collision 9 7
def p44 := collision 9 8

def comparisons1 : Bool :=
  distinguishes p1 p0

theorem row1 : comparisons1 = true := by decide

def comparisons2 : Bool :=
  distinguishes p2 p0 &&
  distinguishes p2 p1

theorem row2 : comparisons2 = true := by decide

def comparisons3 : Bool :=
  distinguishes p3 p0 &&
  distinguishes p3 p1 &&
  distinguishes p3 p2

theorem row3 : comparisons3 = true := by decide

def comparisons4 : Bool :=
  distinguishes p4 p0 &&
  distinguishes p4 p1 &&
  distinguishes p4 p2 &&
  distinguishes p4 p3

theorem row4 : comparisons4 = true := by decide

def comparisons5 : Bool :=
  distinguishes p5 p0 &&
  distinguishes p5 p1 &&
  distinguishes p5 p2 &&
  distinguishes p5 p3 &&
  distinguishes p5 p4

theorem row5 : comparisons5 = true := by decide

def comparisons6 : Bool :=
  distinguishes p6 p0 &&
  distinguishes p6 p1 &&
  distinguishes p6 p2 &&
  distinguishes p6 p3 &&
  distinguishes p6 p4 &&
  distinguishes p6 p5

theorem row6 : comparisons6 = true := by decide

def comparisons7 : Bool :=
  distinguishes p7 p0 &&
  distinguishes p7 p1 &&
  distinguishes p7 p2 &&
  distinguishes p7 p3 &&
  distinguishes p7 p4 &&
  distinguishes p7 p5 &&
  distinguishes p7 p6

theorem row7 : comparisons7 = true := by decide

def comparisons8 : Bool :=
  distinguishes p8 p0 &&
  distinguishes p8 p1 &&
  distinguishes p8 p2 &&
  distinguishes p8 p3 &&
  distinguishes p8 p4 &&
  distinguishes p8 p5 &&
  distinguishes p8 p6 &&
  distinguishes p8 p7

theorem row8 : comparisons8 = true := by decide

def comparisons9 : Bool :=
  distinguishes p9 p0 &&
  distinguishes p9 p1 &&
  distinguishes p9 p2 &&
  distinguishes p9 p3 &&
  distinguishes p9 p4 &&
  distinguishes p9 p5 &&
  distinguishes p9 p6 &&
  distinguishes p9 p7 &&
  distinguishes p9 p8

theorem row9 : comparisons9 = true := by decide

def comparisons10 : Bool :=
  distinguishes p10 p0 &&
  distinguishes p10 p1 &&
  distinguishes p10 p2 &&
  distinguishes p10 p3 &&
  distinguishes p10 p4 &&
  distinguishes p10 p5 &&
  distinguishes p10 p6 &&
  distinguishes p10 p7 &&
  distinguishes p10 p8 &&
  distinguishes p10 p9

theorem row10 : comparisons10 = true := by decide

def comparisons11 : Bool :=
  distinguishes p11 p0 &&
  distinguishes p11 p1 &&
  distinguishes p11 p2 &&
  distinguishes p11 p3 &&
  distinguishes p11 p4 &&
  distinguishes p11 p5 &&
  distinguishes p11 p6 &&
  distinguishes p11 p7 &&
  distinguishes p11 p8 &&
  distinguishes p11 p9 &&
  distinguishes p11 p10

theorem row11 : comparisons11 = true := by decide

def comparisons12 : Bool :=
  distinguishes p12 p0 &&
  distinguishes p12 p1 &&
  distinguishes p12 p2 &&
  distinguishes p12 p3 &&
  distinguishes p12 p4 &&
  distinguishes p12 p5 &&
  distinguishes p12 p6 &&
  distinguishes p12 p7 &&
  distinguishes p12 p8 &&
  distinguishes p12 p9 &&
  distinguishes p12 p10 &&
  distinguishes p12 p11

theorem row12 : comparisons12 = true := by decide

def comparisons13 : Bool :=
  distinguishes p13 p0 &&
  distinguishes p13 p1 &&
  distinguishes p13 p2 &&
  distinguishes p13 p3 &&
  distinguishes p13 p4 &&
  distinguishes p13 p5 &&
  distinguishes p13 p6 &&
  distinguishes p13 p7 &&
  distinguishes p13 p8 &&
  distinguishes p13 p9 &&
  distinguishes p13 p10 &&
  distinguishes p13 p11 &&
  distinguishes p13 p12

theorem row13 : comparisons13 = true := by decide

def comparisons14 : Bool :=
  distinguishes p14 p0 &&
  distinguishes p14 p1 &&
  distinguishes p14 p2 &&
  distinguishes p14 p3 &&
  distinguishes p14 p4 &&
  distinguishes p14 p5 &&
  distinguishes p14 p6 &&
  distinguishes p14 p7 &&
  distinguishes p14 p8 &&
  distinguishes p14 p9 &&
  distinguishes p14 p10 &&
  distinguishes p14 p11 &&
  distinguishes p14 p12 &&
  distinguishes p14 p13

theorem row14 : comparisons14 = true := by decide

def comparisons15 : Bool :=
  distinguishes p15 p0 &&
  distinguishes p15 p1 &&
  distinguishes p15 p2 &&
  distinguishes p15 p3 &&
  distinguishes p15 p4 &&
  distinguishes p15 p5 &&
  distinguishes p15 p6 &&
  distinguishes p15 p7 &&
  distinguishes p15 p8 &&
  distinguishes p15 p9 &&
  distinguishes p15 p10 &&
  distinguishes p15 p11 &&
  distinguishes p15 p12 &&
  distinguishes p15 p13 &&
  distinguishes p15 p14

theorem row15 : comparisons15 = true := by decide

def comparisons16 : Bool :=
  distinguishes p16 p0 &&
  distinguishes p16 p1 &&
  distinguishes p16 p2 &&
  distinguishes p16 p3 &&
  distinguishes p16 p4 &&
  distinguishes p16 p5 &&
  distinguishes p16 p6 &&
  distinguishes p16 p7 &&
  distinguishes p16 p8 &&
  distinguishes p16 p9 &&
  distinguishes p16 p10 &&
  distinguishes p16 p11 &&
  distinguishes p16 p12 &&
  distinguishes p16 p13 &&
  distinguishes p16 p14 &&
  distinguishes p16 p15

theorem row16 : comparisons16 = true := by decide

def comparisons17 : Bool :=
  distinguishes p17 p0 &&
  distinguishes p17 p1 &&
  distinguishes p17 p2 &&
  distinguishes p17 p3 &&
  distinguishes p17 p4 &&
  distinguishes p17 p5 &&
  distinguishes p17 p6 &&
  distinguishes p17 p7 &&
  distinguishes p17 p8 &&
  distinguishes p17 p9 &&
  distinguishes p17 p10 &&
  distinguishes p17 p11 &&
  distinguishes p17 p12 &&
  distinguishes p17 p13 &&
  distinguishes p17 p14 &&
  distinguishes p17 p15 &&
  distinguishes p17 p16

theorem row17 : comparisons17 = true := by decide

def comparisons18 : Bool :=
  distinguishes p18 p0 &&
  distinguishes p18 p1 &&
  distinguishes p18 p2 &&
  distinguishes p18 p3 &&
  distinguishes p18 p4 &&
  distinguishes p18 p5 &&
  distinguishes p18 p6 &&
  distinguishes p18 p7 &&
  distinguishes p18 p8 &&
  distinguishes p18 p9 &&
  distinguishes p18 p10 &&
  distinguishes p18 p11 &&
  distinguishes p18 p12 &&
  distinguishes p18 p13 &&
  distinguishes p18 p14 &&
  distinguishes p18 p15 &&
  distinguishes p18 p16 &&
  distinguishes p18 p17

theorem row18 : comparisons18 = true := by decide

def comparisons19 : Bool :=
  distinguishes p19 p0 &&
  distinguishes p19 p1 &&
  distinguishes p19 p2 &&
  distinguishes p19 p3 &&
  distinguishes p19 p4 &&
  distinguishes p19 p5 &&
  distinguishes p19 p6 &&
  distinguishes p19 p7 &&
  distinguishes p19 p8 &&
  distinguishes p19 p9 &&
  distinguishes p19 p10 &&
  distinguishes p19 p11 &&
  distinguishes p19 p12 &&
  distinguishes p19 p13 &&
  distinguishes p19 p14 &&
  distinguishes p19 p15 &&
  distinguishes p19 p16 &&
  distinguishes p19 p17 &&
  distinguishes p19 p18

theorem row19 : comparisons19 = true := by decide

def comparisons20 : Bool :=
  distinguishes p20 p0 &&
  distinguishes p20 p1 &&
  distinguishes p20 p2 &&
  distinguishes p20 p3 &&
  distinguishes p20 p4 &&
  distinguishes p20 p5 &&
  distinguishes p20 p6 &&
  distinguishes p20 p7 &&
  distinguishes p20 p8 &&
  distinguishes p20 p9 &&
  distinguishes p20 p10 &&
  distinguishes p20 p11 &&
  distinguishes p20 p12 &&
  distinguishes p20 p13 &&
  distinguishes p20 p14 &&
  distinguishes p20 p15 &&
  distinguishes p20 p16 &&
  distinguishes p20 p17 &&
  distinguishes p20 p18 &&
  distinguishes p20 p19

theorem row20 : comparisons20 = true := by decide

def comparisons21 : Bool :=
  distinguishes p21 p0 &&
  distinguishes p21 p1 &&
  distinguishes p21 p2 &&
  distinguishes p21 p3 &&
  distinguishes p21 p4 &&
  distinguishes p21 p5 &&
  distinguishes p21 p6 &&
  distinguishes p21 p7 &&
  distinguishes p21 p8 &&
  distinguishes p21 p9 &&
  distinguishes p21 p10 &&
  distinguishes p21 p11 &&
  distinguishes p21 p12 &&
  distinguishes p21 p13 &&
  distinguishes p21 p14 &&
  distinguishes p21 p15 &&
  distinguishes p21 p16 &&
  distinguishes p21 p17 &&
  distinguishes p21 p18 &&
  distinguishes p21 p19 &&
  distinguishes p21 p20

theorem row21 : comparisons21 = true := by decide

def comparisons22 : Bool :=
  distinguishes p22 p0 &&
  distinguishes p22 p1 &&
  distinguishes p22 p2 &&
  distinguishes p22 p3 &&
  distinguishes p22 p4 &&
  distinguishes p22 p5 &&
  distinguishes p22 p6 &&
  distinguishes p22 p7 &&
  distinguishes p22 p8 &&
  distinguishes p22 p9 &&
  distinguishes p22 p10 &&
  distinguishes p22 p11 &&
  distinguishes p22 p12 &&
  distinguishes p22 p13 &&
  distinguishes p22 p14 &&
  distinguishes p22 p15 &&
  distinguishes p22 p16 &&
  distinguishes p22 p17 &&
  distinguishes p22 p18 &&
  distinguishes p22 p19 &&
  distinguishes p22 p20 &&
  distinguishes p22 p21

theorem row22 : comparisons22 = true := by decide

def comparisons23 : Bool :=
  distinguishes p23 p0 &&
  distinguishes p23 p1 &&
  distinguishes p23 p2 &&
  distinguishes p23 p3 &&
  distinguishes p23 p4 &&
  distinguishes p23 p5 &&
  distinguishes p23 p6 &&
  distinguishes p23 p7 &&
  distinguishes p23 p8 &&
  distinguishes p23 p9 &&
  distinguishes p23 p10 &&
  distinguishes p23 p11 &&
  distinguishes p23 p12 &&
  distinguishes p23 p13 &&
  distinguishes p23 p14 &&
  distinguishes p23 p15 &&
  distinguishes p23 p16 &&
  distinguishes p23 p17 &&
  distinguishes p23 p18 &&
  distinguishes p23 p19 &&
  distinguishes p23 p20 &&
  distinguishes p23 p21 &&
  distinguishes p23 p22

theorem row23 : comparisons23 = true := by decide

def comparisons24 : Bool :=
  distinguishes p24 p0 &&
  distinguishes p24 p1 &&
  distinguishes p24 p2 &&
  distinguishes p24 p3 &&
  distinguishes p24 p4 &&
  distinguishes p24 p5 &&
  distinguishes p24 p6 &&
  distinguishes p24 p7 &&
  distinguishes p24 p8 &&
  distinguishes p24 p9 &&
  distinguishes p24 p10 &&
  distinguishes p24 p11 &&
  distinguishes p24 p12 &&
  distinguishes p24 p13 &&
  distinguishes p24 p14 &&
  distinguishes p24 p15 &&
  distinguishes p24 p16 &&
  distinguishes p24 p17 &&
  distinguishes p24 p18 &&
  distinguishes p24 p19 &&
  distinguishes p24 p20 &&
  distinguishes p24 p21 &&
  distinguishes p24 p22 &&
  distinguishes p24 p23

theorem row24 : comparisons24 = true := by decide

def comparisons25 : Bool :=
  distinguishes p25 p0 &&
  distinguishes p25 p1 &&
  distinguishes p25 p2 &&
  distinguishes p25 p3 &&
  distinguishes p25 p4 &&
  distinguishes p25 p5 &&
  distinguishes p25 p6 &&
  distinguishes p25 p7 &&
  distinguishes p25 p8 &&
  distinguishes p25 p9 &&
  distinguishes p25 p10 &&
  distinguishes p25 p11 &&
  distinguishes p25 p12 &&
  distinguishes p25 p13 &&
  distinguishes p25 p14 &&
  distinguishes p25 p15 &&
  distinguishes p25 p16 &&
  distinguishes p25 p17 &&
  distinguishes p25 p18 &&
  distinguishes p25 p19 &&
  distinguishes p25 p20 &&
  distinguishes p25 p21 &&
  distinguishes p25 p22 &&
  distinguishes p25 p23 &&
  distinguishes p25 p24

theorem row25 : comparisons25 = true := by decide

def comparisons26 : Bool :=
  distinguishes p26 p0 &&
  distinguishes p26 p1 &&
  distinguishes p26 p2 &&
  distinguishes p26 p3 &&
  distinguishes p26 p4 &&
  distinguishes p26 p5 &&
  distinguishes p26 p6 &&
  distinguishes p26 p7 &&
  distinguishes p26 p8 &&
  distinguishes p26 p9 &&
  distinguishes p26 p10 &&
  distinguishes p26 p11 &&
  distinguishes p26 p12 &&
  distinguishes p26 p13 &&
  distinguishes p26 p14 &&
  distinguishes p26 p15 &&
  distinguishes p26 p16 &&
  distinguishes p26 p17 &&
  distinguishes p26 p18 &&
  distinguishes p26 p19 &&
  distinguishes p26 p20 &&
  distinguishes p26 p21 &&
  distinguishes p26 p22 &&
  distinguishes p26 p23 &&
  distinguishes p26 p24 &&
  distinguishes p26 p25

theorem row26 : comparisons26 = true := by decide

def comparisons27 : Bool :=
  distinguishes p27 p0 &&
  distinguishes p27 p1 &&
  distinguishes p27 p2 &&
  distinguishes p27 p3 &&
  distinguishes p27 p4 &&
  distinguishes p27 p5 &&
  distinguishes p27 p6 &&
  distinguishes p27 p7 &&
  distinguishes p27 p8 &&
  distinguishes p27 p9 &&
  distinguishes p27 p10 &&
  distinguishes p27 p11 &&
  distinguishes p27 p12 &&
  distinguishes p27 p13 &&
  distinguishes p27 p14 &&
  distinguishes p27 p15 &&
  distinguishes p27 p16 &&
  distinguishes p27 p17 &&
  distinguishes p27 p18 &&
  distinguishes p27 p19 &&
  distinguishes p27 p20 &&
  distinguishes p27 p21 &&
  distinguishes p27 p22 &&
  distinguishes p27 p23 &&
  distinguishes p27 p24 &&
  distinguishes p27 p25 &&
  distinguishes p27 p26

theorem row27 : comparisons27 = true := by decide

def comparisons28 : Bool :=
  distinguishes p28 p0 &&
  distinguishes p28 p1 &&
  distinguishes p28 p2 &&
  distinguishes p28 p3 &&
  distinguishes p28 p4 &&
  distinguishes p28 p5 &&
  distinguishes p28 p6 &&
  distinguishes p28 p7 &&
  distinguishes p28 p8 &&
  distinguishes p28 p9 &&
  distinguishes p28 p10 &&
  distinguishes p28 p11 &&
  distinguishes p28 p12 &&
  distinguishes p28 p13 &&
  distinguishes p28 p14 &&
  distinguishes p28 p15 &&
  distinguishes p28 p16 &&
  distinguishes p28 p17 &&
  distinguishes p28 p18 &&
  distinguishes p28 p19 &&
  distinguishes p28 p20 &&
  distinguishes p28 p21 &&
  distinguishes p28 p22 &&
  distinguishes p28 p23 &&
  distinguishes p28 p24 &&
  distinguishes p28 p25 &&
  distinguishes p28 p26 &&
  distinguishes p28 p27

theorem row28 : comparisons28 = true := by decide

def comparisons29 : Bool :=
  distinguishes p29 p0 &&
  distinguishes p29 p1 &&
  distinguishes p29 p2 &&
  distinguishes p29 p3 &&
  distinguishes p29 p4 &&
  distinguishes p29 p5 &&
  distinguishes p29 p6 &&
  distinguishes p29 p7 &&
  distinguishes p29 p8 &&
  distinguishes p29 p9 &&
  distinguishes p29 p10 &&
  distinguishes p29 p11 &&
  distinguishes p29 p12 &&
  distinguishes p29 p13 &&
  distinguishes p29 p14 &&
  distinguishes p29 p15 &&
  distinguishes p29 p16 &&
  distinguishes p29 p17 &&
  distinguishes p29 p18 &&
  distinguishes p29 p19 &&
  distinguishes p29 p20 &&
  distinguishes p29 p21 &&
  distinguishes p29 p22 &&
  distinguishes p29 p23 &&
  distinguishes p29 p24 &&
  distinguishes p29 p25 &&
  distinguishes p29 p26 &&
  distinguishes p29 p27 &&
  distinguishes p29 p28

theorem row29 : comparisons29 = true := by decide

def comparisons30 : Bool :=
  distinguishes p30 p0 &&
  distinguishes p30 p1 &&
  distinguishes p30 p2 &&
  distinguishes p30 p3 &&
  distinguishes p30 p4 &&
  distinguishes p30 p5 &&
  distinguishes p30 p6 &&
  distinguishes p30 p7 &&
  distinguishes p30 p8 &&
  distinguishes p30 p9 &&
  distinguishes p30 p10 &&
  distinguishes p30 p11 &&
  distinguishes p30 p12 &&
  distinguishes p30 p13 &&
  distinguishes p30 p14 &&
  distinguishes p30 p15 &&
  distinguishes p30 p16 &&
  distinguishes p30 p17 &&
  distinguishes p30 p18 &&
  distinguishes p30 p19 &&
  distinguishes p30 p20 &&
  distinguishes p30 p21 &&
  distinguishes p30 p22 &&
  distinguishes p30 p23 &&
  distinguishes p30 p24 &&
  distinguishes p30 p25 &&
  distinguishes p30 p26 &&
  distinguishes p30 p27 &&
  distinguishes p30 p28 &&
  distinguishes p30 p29

theorem row30 : comparisons30 = true := by decide

def comparisons31 : Bool :=
  distinguishes p31 p0 &&
  distinguishes p31 p1 &&
  distinguishes p31 p2 &&
  distinguishes p31 p3 &&
  distinguishes p31 p4 &&
  distinguishes p31 p5 &&
  distinguishes p31 p6 &&
  distinguishes p31 p7 &&
  distinguishes p31 p8 &&
  distinguishes p31 p9 &&
  distinguishes p31 p10 &&
  distinguishes p31 p11 &&
  distinguishes p31 p12 &&
  distinguishes p31 p13 &&
  distinguishes p31 p14 &&
  distinguishes p31 p15 &&
  distinguishes p31 p16 &&
  distinguishes p31 p17 &&
  distinguishes p31 p18 &&
  distinguishes p31 p19 &&
  distinguishes p31 p20 &&
  distinguishes p31 p21 &&
  distinguishes p31 p22 &&
  distinguishes p31 p23 &&
  distinguishes p31 p24 &&
  distinguishes p31 p25 &&
  distinguishes p31 p26 &&
  distinguishes p31 p27 &&
  distinguishes p31 p28 &&
  distinguishes p31 p29 &&
  distinguishes p31 p30

theorem row31 : comparisons31 = true := by decide

def comparisons32 : Bool :=
  distinguishes p32 p0 &&
  distinguishes p32 p1 &&
  distinguishes p32 p2 &&
  distinguishes p32 p3 &&
  distinguishes p32 p4 &&
  distinguishes p32 p5 &&
  distinguishes p32 p6 &&
  distinguishes p32 p7 &&
  distinguishes p32 p8 &&
  distinguishes p32 p9 &&
  distinguishes p32 p10 &&
  distinguishes p32 p11 &&
  distinguishes p32 p12 &&
  distinguishes p32 p13 &&
  distinguishes p32 p14 &&
  distinguishes p32 p15 &&
  distinguishes p32 p16 &&
  distinguishes p32 p17 &&
  distinguishes p32 p18 &&
  distinguishes p32 p19 &&
  distinguishes p32 p20 &&
  distinguishes p32 p21 &&
  distinguishes p32 p22 &&
  distinguishes p32 p23 &&
  distinguishes p32 p24 &&
  distinguishes p32 p25 &&
  distinguishes p32 p26 &&
  distinguishes p32 p27 &&
  distinguishes p32 p28 &&
  distinguishes p32 p29 &&
  distinguishes p32 p30 &&
  distinguishes p32 p31

theorem row32 : comparisons32 = true := by decide

def comparisons33 : Bool :=
  distinguishes p33 p0 &&
  distinguishes p33 p1 &&
  distinguishes p33 p2 &&
  distinguishes p33 p3 &&
  distinguishes p33 p4 &&
  distinguishes p33 p5 &&
  distinguishes p33 p6 &&
  distinguishes p33 p7 &&
  distinguishes p33 p8 &&
  distinguishes p33 p9 &&
  distinguishes p33 p10 &&
  distinguishes p33 p11 &&
  distinguishes p33 p12 &&
  distinguishes p33 p13 &&
  distinguishes p33 p14 &&
  distinguishes p33 p15 &&
  distinguishes p33 p16 &&
  distinguishes p33 p17 &&
  distinguishes p33 p18 &&
  distinguishes p33 p19 &&
  distinguishes p33 p20 &&
  distinguishes p33 p21 &&
  distinguishes p33 p22 &&
  distinguishes p33 p23 &&
  distinguishes p33 p24 &&
  distinguishes p33 p25 &&
  distinguishes p33 p26 &&
  distinguishes p33 p27 &&
  distinguishes p33 p28 &&
  distinguishes p33 p29 &&
  distinguishes p33 p30 &&
  distinguishes p33 p31 &&
  distinguishes p33 p32

theorem row33 : comparisons33 = true := by decide

def comparisons34 : Bool :=
  distinguishes p34 p0 &&
  distinguishes p34 p1 &&
  distinguishes p34 p2 &&
  distinguishes p34 p3 &&
  distinguishes p34 p4 &&
  distinguishes p34 p5 &&
  distinguishes p34 p6 &&
  distinguishes p34 p7 &&
  distinguishes p34 p8 &&
  distinguishes p34 p9 &&
  distinguishes p34 p10 &&
  distinguishes p34 p11 &&
  distinguishes p34 p12 &&
  distinguishes p34 p13 &&
  distinguishes p34 p14 &&
  distinguishes p34 p15 &&
  distinguishes p34 p16 &&
  distinguishes p34 p17 &&
  distinguishes p34 p18 &&
  distinguishes p34 p19 &&
  distinguishes p34 p20 &&
  distinguishes p34 p21 &&
  distinguishes p34 p22 &&
  distinguishes p34 p23 &&
  distinguishes p34 p24 &&
  distinguishes p34 p25 &&
  distinguishes p34 p26 &&
  distinguishes p34 p27 &&
  distinguishes p34 p28 &&
  distinguishes p34 p29 &&
  distinguishes p34 p30 &&
  distinguishes p34 p31 &&
  distinguishes p34 p32 &&
  distinguishes p34 p33

theorem row34 : comparisons34 = true := by decide

def comparisons35 : Bool :=
  distinguishes p35 p0 &&
  distinguishes p35 p1 &&
  distinguishes p35 p2 &&
  distinguishes p35 p3 &&
  distinguishes p35 p4 &&
  distinguishes p35 p5 &&
  distinguishes p35 p6 &&
  distinguishes p35 p7 &&
  distinguishes p35 p8 &&
  distinguishes p35 p9 &&
  distinguishes p35 p10 &&
  distinguishes p35 p11 &&
  distinguishes p35 p12 &&
  distinguishes p35 p13 &&
  distinguishes p35 p14 &&
  distinguishes p35 p15 &&
  distinguishes p35 p16 &&
  distinguishes p35 p17 &&
  distinguishes p35 p18 &&
  distinguishes p35 p19 &&
  distinguishes p35 p20 &&
  distinguishes p35 p21 &&
  distinguishes p35 p22 &&
  distinguishes p35 p23 &&
  distinguishes p35 p24 &&
  distinguishes p35 p25 &&
  distinguishes p35 p26 &&
  distinguishes p35 p27 &&
  distinguishes p35 p28 &&
  distinguishes p35 p29 &&
  distinguishes p35 p30 &&
  distinguishes p35 p31 &&
  distinguishes p35 p32 &&
  distinguishes p35 p33 &&
  distinguishes p35 p34

theorem row35 : comparisons35 = true := by decide

def comparisons36 : Bool :=
  distinguishes p36 p0 &&
  distinguishes p36 p1 &&
  distinguishes p36 p2 &&
  distinguishes p36 p3 &&
  distinguishes p36 p4 &&
  distinguishes p36 p5 &&
  distinguishes p36 p6 &&
  distinguishes p36 p7 &&
  distinguishes p36 p8 &&
  distinguishes p36 p9 &&
  distinguishes p36 p10 &&
  distinguishes p36 p11 &&
  distinguishes p36 p12 &&
  distinguishes p36 p13 &&
  distinguishes p36 p14 &&
  distinguishes p36 p15 &&
  distinguishes p36 p16 &&
  distinguishes p36 p17 &&
  distinguishes p36 p18 &&
  distinguishes p36 p19 &&
  distinguishes p36 p20 &&
  distinguishes p36 p21 &&
  distinguishes p36 p22 &&
  distinguishes p36 p23 &&
  distinguishes p36 p24 &&
  distinguishes p36 p25 &&
  distinguishes p36 p26 &&
  distinguishes p36 p27 &&
  distinguishes p36 p28 &&
  distinguishes p36 p29 &&
  distinguishes p36 p30 &&
  distinguishes p36 p31 &&
  distinguishes p36 p32 &&
  distinguishes p36 p33 &&
  distinguishes p36 p34 &&
  distinguishes p36 p35

theorem row36 : comparisons36 = true := by decide

def comparisons37 : Bool :=
  distinguishes p37 p0 &&
  distinguishes p37 p1 &&
  distinguishes p37 p2 &&
  distinguishes p37 p3 &&
  distinguishes p37 p4 &&
  distinguishes p37 p5 &&
  distinguishes p37 p6 &&
  distinguishes p37 p7 &&
  distinguishes p37 p8 &&
  distinguishes p37 p9 &&
  distinguishes p37 p10 &&
  distinguishes p37 p11 &&
  distinguishes p37 p12 &&
  distinguishes p37 p13 &&
  distinguishes p37 p14 &&
  distinguishes p37 p15 &&
  distinguishes p37 p16 &&
  distinguishes p37 p17 &&
  distinguishes p37 p18 &&
  distinguishes p37 p19 &&
  distinguishes p37 p20 &&
  distinguishes p37 p21 &&
  distinguishes p37 p22 &&
  distinguishes p37 p23 &&
  distinguishes p37 p24 &&
  distinguishes p37 p25 &&
  distinguishes p37 p26 &&
  distinguishes p37 p27 &&
  distinguishes p37 p28 &&
  distinguishes p37 p29 &&
  distinguishes p37 p30 &&
  distinguishes p37 p31 &&
  distinguishes p37 p32 &&
  distinguishes p37 p33 &&
  distinguishes p37 p34 &&
  distinguishes p37 p35 &&
  distinguishes p37 p36

theorem row37 : comparisons37 = true := by decide

def comparisons38 : Bool :=
  distinguishes p38 p0 &&
  distinguishes p38 p1 &&
  distinguishes p38 p2 &&
  distinguishes p38 p3 &&
  distinguishes p38 p4 &&
  distinguishes p38 p5 &&
  distinguishes p38 p6 &&
  distinguishes p38 p7 &&
  distinguishes p38 p8 &&
  distinguishes p38 p9 &&
  distinguishes p38 p10 &&
  distinguishes p38 p11 &&
  distinguishes p38 p12 &&
  distinguishes p38 p13 &&
  distinguishes p38 p14 &&
  distinguishes p38 p15 &&
  distinguishes p38 p16 &&
  distinguishes p38 p17 &&
  distinguishes p38 p18 &&
  distinguishes p38 p19 &&
  distinguishes p38 p20 &&
  distinguishes p38 p21 &&
  distinguishes p38 p22 &&
  distinguishes p38 p23 &&
  distinguishes p38 p24 &&
  distinguishes p38 p25 &&
  distinguishes p38 p26 &&
  distinguishes p38 p27 &&
  distinguishes p38 p28 &&
  distinguishes p38 p29 &&
  distinguishes p38 p30 &&
  distinguishes p38 p31 &&
  distinguishes p38 p32 &&
  distinguishes p38 p33 &&
  distinguishes p38 p34 &&
  distinguishes p38 p35 &&
  distinguishes p38 p36 &&
  distinguishes p38 p37

theorem row38 : comparisons38 = true := by decide

def comparisons39 : Bool :=
  distinguishes p39 p0 &&
  distinguishes p39 p1 &&
  distinguishes p39 p2 &&
  distinguishes p39 p3 &&
  distinguishes p39 p4 &&
  distinguishes p39 p5 &&
  distinguishes p39 p6 &&
  distinguishes p39 p7 &&
  distinguishes p39 p8 &&
  distinguishes p39 p9 &&
  distinguishes p39 p10 &&
  distinguishes p39 p11 &&
  distinguishes p39 p12 &&
  distinguishes p39 p13 &&
  distinguishes p39 p14 &&
  distinguishes p39 p15 &&
  distinguishes p39 p16 &&
  distinguishes p39 p17 &&
  distinguishes p39 p18 &&
  distinguishes p39 p19 &&
  distinguishes p39 p20 &&
  distinguishes p39 p21 &&
  distinguishes p39 p22 &&
  distinguishes p39 p23 &&
  distinguishes p39 p24 &&
  distinguishes p39 p25 &&
  distinguishes p39 p26 &&
  distinguishes p39 p27 &&
  distinguishes p39 p28 &&
  distinguishes p39 p29 &&
  distinguishes p39 p30 &&
  distinguishes p39 p31 &&
  distinguishes p39 p32 &&
  distinguishes p39 p33 &&
  distinguishes p39 p34 &&
  distinguishes p39 p35 &&
  distinguishes p39 p36 &&
  distinguishes p39 p37 &&
  distinguishes p39 p38

theorem row39 : comparisons39 = true := by decide

def comparisons40 : Bool :=
  distinguishes p40 p0 &&
  distinguishes p40 p1 &&
  distinguishes p40 p2 &&
  distinguishes p40 p3 &&
  distinguishes p40 p4 &&
  distinguishes p40 p5 &&
  distinguishes p40 p6 &&
  distinguishes p40 p7 &&
  distinguishes p40 p8 &&
  distinguishes p40 p9 &&
  distinguishes p40 p10 &&
  distinguishes p40 p11 &&
  distinguishes p40 p12 &&
  distinguishes p40 p13 &&
  distinguishes p40 p14 &&
  distinguishes p40 p15 &&
  distinguishes p40 p16 &&
  distinguishes p40 p17 &&
  distinguishes p40 p18 &&
  distinguishes p40 p19 &&
  distinguishes p40 p20 &&
  distinguishes p40 p21 &&
  distinguishes p40 p22 &&
  distinguishes p40 p23 &&
  distinguishes p40 p24 &&
  distinguishes p40 p25 &&
  distinguishes p40 p26 &&
  distinguishes p40 p27 &&
  distinguishes p40 p28 &&
  distinguishes p40 p29 &&
  distinguishes p40 p30 &&
  distinguishes p40 p31 &&
  distinguishes p40 p32 &&
  distinguishes p40 p33 &&
  distinguishes p40 p34 &&
  distinguishes p40 p35 &&
  distinguishes p40 p36 &&
  distinguishes p40 p37 &&
  distinguishes p40 p38 &&
  distinguishes p40 p39

theorem row40 : comparisons40 = true := by decide

def comparisons41 : Bool :=
  distinguishes p41 p0 &&
  distinguishes p41 p1 &&
  distinguishes p41 p2 &&
  distinguishes p41 p3 &&
  distinguishes p41 p4 &&
  distinguishes p41 p5 &&
  distinguishes p41 p6 &&
  distinguishes p41 p7 &&
  distinguishes p41 p8 &&
  distinguishes p41 p9 &&
  distinguishes p41 p10 &&
  distinguishes p41 p11 &&
  distinguishes p41 p12 &&
  distinguishes p41 p13 &&
  distinguishes p41 p14 &&
  distinguishes p41 p15 &&
  distinguishes p41 p16 &&
  distinguishes p41 p17 &&
  distinguishes p41 p18 &&
  distinguishes p41 p19 &&
  distinguishes p41 p20 &&
  distinguishes p41 p21 &&
  distinguishes p41 p22 &&
  distinguishes p41 p23 &&
  distinguishes p41 p24 &&
  distinguishes p41 p25 &&
  distinguishes p41 p26 &&
  distinguishes p41 p27 &&
  distinguishes p41 p28 &&
  distinguishes p41 p29 &&
  distinguishes p41 p30 &&
  distinguishes p41 p31 &&
  distinguishes p41 p32 &&
  distinguishes p41 p33 &&
  distinguishes p41 p34 &&
  distinguishes p41 p35 &&
  distinguishes p41 p36 &&
  distinguishes p41 p37 &&
  distinguishes p41 p38 &&
  distinguishes p41 p39 &&
  distinguishes p41 p40

theorem row41 : comparisons41 = true := by decide

def comparisons42 : Bool :=
  distinguishes p42 p0 &&
  distinguishes p42 p1 &&
  distinguishes p42 p2 &&
  distinguishes p42 p3 &&
  distinguishes p42 p4 &&
  distinguishes p42 p5 &&
  distinguishes p42 p6 &&
  distinguishes p42 p7 &&
  distinguishes p42 p8 &&
  distinguishes p42 p9 &&
  distinguishes p42 p10 &&
  distinguishes p42 p11 &&
  distinguishes p42 p12 &&
  distinguishes p42 p13 &&
  distinguishes p42 p14 &&
  distinguishes p42 p15 &&
  distinguishes p42 p16 &&
  distinguishes p42 p17 &&
  distinguishes p42 p18 &&
  distinguishes p42 p19 &&
  distinguishes p42 p20 &&
  distinguishes p42 p21 &&
  distinguishes p42 p22 &&
  distinguishes p42 p23 &&
  distinguishes p42 p24 &&
  distinguishes p42 p25 &&
  distinguishes p42 p26 &&
  distinguishes p42 p27 &&
  distinguishes p42 p28 &&
  distinguishes p42 p29 &&
  distinguishes p42 p30 &&
  distinguishes p42 p31 &&
  distinguishes p42 p32 &&
  distinguishes p42 p33 &&
  distinguishes p42 p34 &&
  distinguishes p42 p35 &&
  distinguishes p42 p36 &&
  distinguishes p42 p37 &&
  distinguishes p42 p38 &&
  distinguishes p42 p39 &&
  distinguishes p42 p40 &&
  distinguishes p42 p41

theorem row42 : comparisons42 = true := by decide

def comparisons43 : Bool :=
  distinguishes p43 p0 &&
  distinguishes p43 p1 &&
  distinguishes p43 p2 &&
  distinguishes p43 p3 &&
  distinguishes p43 p4 &&
  distinguishes p43 p5 &&
  distinguishes p43 p6 &&
  distinguishes p43 p7 &&
  distinguishes p43 p8 &&
  distinguishes p43 p9 &&
  distinguishes p43 p10 &&
  distinguishes p43 p11 &&
  distinguishes p43 p12 &&
  distinguishes p43 p13 &&
  distinguishes p43 p14 &&
  distinguishes p43 p15 &&
  distinguishes p43 p16 &&
  distinguishes p43 p17 &&
  distinguishes p43 p18 &&
  distinguishes p43 p19 &&
  distinguishes p43 p20 &&
  distinguishes p43 p21 &&
  distinguishes p43 p22 &&
  distinguishes p43 p23 &&
  distinguishes p43 p24 &&
  distinguishes p43 p25 &&
  distinguishes p43 p26 &&
  distinguishes p43 p27 &&
  distinguishes p43 p28 &&
  distinguishes p43 p29 &&
  distinguishes p43 p30 &&
  distinguishes p43 p31 &&
  distinguishes p43 p32 &&
  distinguishes p43 p33 &&
  distinguishes p43 p34 &&
  distinguishes p43 p35 &&
  distinguishes p43 p36 &&
  distinguishes p43 p37 &&
  distinguishes p43 p38 &&
  distinguishes p43 p39 &&
  distinguishes p43 p40 &&
  distinguishes p43 p41 &&
  distinguishes p43 p42

theorem row43 : comparisons43 = true := by decide

def comparisons44 : Bool :=
  distinguishes p44 p0 &&
  distinguishes p44 p1 &&
  distinguishes p44 p2 &&
  distinguishes p44 p3 &&
  distinguishes p44 p4 &&
  distinguishes p44 p5 &&
  distinguishes p44 p6 &&
  distinguishes p44 p7 &&
  distinguishes p44 p8 &&
  distinguishes p44 p9 &&
  distinguishes p44 p10 &&
  distinguishes p44 p11 &&
  distinguishes p44 p12 &&
  distinguishes p44 p13 &&
  distinguishes p44 p14 &&
  distinguishes p44 p15 &&
  distinguishes p44 p16 &&
  distinguishes p44 p17 &&
  distinguishes p44 p18 &&
  distinguishes p44 p19 &&
  distinguishes p44 p20 &&
  distinguishes p44 p21 &&
  distinguishes p44 p22 &&
  distinguishes p44 p23 &&
  distinguishes p44 p24 &&
  distinguishes p44 p25 &&
  distinguishes p44 p26 &&
  distinguishes p44 p27 &&
  distinguishes p44 p28 &&
  distinguishes p44 p29 &&
  distinguishes p44 p30 &&
  distinguishes p44 p31 &&
  distinguishes p44 p32 &&
  distinguishes p44 p33 &&
  distinguishes p44 p34 &&
  distinguishes p44 p35 &&
  distinguishes p44 p36 &&
  distinguishes p44 p37 &&
  distinguishes p44 p38 &&
  distinguishes p44 p39 &&
  distinguishes p44 p40 &&
  distinguishes p44 p41 &&
  distinguishes p44 p42 &&
  distinguishes p44 p43

theorem row44 : comparisons44 = true := by decide

theorem all_specialized_minors :
    comparisons1 = true ∧
    comparisons2 = true ∧
    comparisons3 = true ∧
    comparisons4 = true ∧
    comparisons5 = true ∧
    comparisons6 = true ∧
    comparisons7 = true ∧
    comparisons8 = true ∧
    comparisons9 = true ∧
    comparisons10 = true ∧
    comparisons11 = true ∧
    comparisons12 = true ∧
    comparisons13 = true ∧
    comparisons14 = true ∧
    comparisons15 = true ∧
    comparisons16 = true ∧
    comparisons17 = true ∧
    comparisons18 = true ∧
    comparisons19 = true ∧
    comparisons20 = true ∧
    comparisons21 = true ∧
    comparisons22 = true ∧
    comparisons23 = true ∧
    comparisons24 = true ∧
    comparisons25 = true ∧
    comparisons26 = true ∧
    comparisons27 = true ∧
    comparisons28 = true ∧
    comparisons29 = true ∧
    comparisons30 = true ∧
    comparisons31 = true ∧
    comparisons32 = true ∧
    comparisons33 = true ∧
    comparisons34 = true ∧
    comparisons35 = true ∧
    comparisons36 = true ∧
    comparisons37 = true ∧
    comparisons38 = true ∧
    comparisons39 = true ∧
    comparisons40 = true ∧
    comparisons41 = true ∧
    comparisons42 = true ∧
    comparisons43 = true ∧
    comparisons44 = true :=
  ⟨row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44⟩

end Erdos132.IntersectingLineRows

#print axioms Erdos132.IntersectingLineRows.all_specialized_minors
