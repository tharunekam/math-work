import Mathlib

/-! Uniformly spaced abscissae are impossible for three specified abstract
16-point colorings. Each positive linear combination cancels all sixteen ordinates. -/
namespace UniformSpacing

def area (y : Nat → ℝ) (a b c : Nat) : ℝ :=
  ((c : ℝ) - b) * y a - ((c : ℝ) - a) * y b + ((b : ℝ) - a) * y c

def sign (mask a b c : Nat) : Bool :=
  mask.testBit (c * (c - 1) * (c - 2) / 6 + b * (b - 1) / 2 + a)

def Realizes (mask : Nat) (y : Nat → ℝ) : Prop :=
  ∀ a b c : Nat, a < b → b < c → c < 16 →
    0 < (if sign mask a b c = true then area y a b c else -(area y a b c))

theorem affine_abscissae (u d : ℝ) (y : Nat → ℝ) (a b c : Nat) :
    ((u + d * b) - (u + d * a)) * (y c - y a) -
    ((u + d * c) - (u + d * a)) * (y b - y a) = d * area y a b c := by
  unfold area
  ring

def mask644 : Nat := 0xafe04917f0923f8002448011000922ff1247f800489002200bfc5f9fe003f2600cc01247fc00489002200ff801fd300660000489002200fe9863320980330003dc07ba0e0000

theorem noUniform644 : ¬ ∃ y : Nat → ℝ, Realizes mask644 y := by
  rintro ⟨y, hy⟩
  have h0 : 0 < -area y 2 4 12 := by
    have hb : sign mask644 2 4 12 = false := by decide +kernel
    simpa [hb] using hy 2 4 12 (by decide) (by decide) (by decide)
  have h1 : 0 < area y 1 5 7 := by
    have hb : sign mask644 1 5 7 = true := by decide +kernel
    simpa [hb] using hy 1 5 7 (by decide) (by decide) (by decide)
  have h2 : 0 < -area y 1 10 13 := by
    have hb : sign mask644 1 10 13 = false := by decide +kernel
    simpa [hb] using hy 1 10 13 (by decide) (by decide) (by decide)
  have h3 : 0 < area y 2 5 13 := by
    have hb : sign mask644 2 5 13 = true := by decide +kernel
    simpa [hb] using hy 2 5 13 (by decide) (by decide) (by decide)
  have h4 : 0 < area y 2 3 9 := by
    have hb : sign mask644 2 3 9 = true := by decide +kernel
    simpa [hb] using hy 2 3 9 (by decide) (by decide) (by decide)
  have h5 : 0 < area y 1 4 5 := by
    have hb : sign mask644 1 4 5 = true := by decide +kernel
    simpa [hb] using hy 1 4 5 (by decide) (by decide) (by decide)
  have h6 : 0 < area y 1 10 12 := by
    have hb : sign mask644 1 10 12 = true := by decide +kernel
    simpa [hb] using hy 1 10 12 (by decide) (by decide) (by decide)
  have h7 : 0 < -area y 1 4 9 := by
    have hb : sign mask644 1 4 9 = false := by decide +kernel
    simpa [hb] using hy 1 4 9 (by decide) (by decide) (by decide)
  have h8 : 0 < -area y 2 3 7 := by
    have hb : sign mask644 2 3 7 = false := by decide +kernel
    simpa [hb] using hy 2 3 7 (by decide) (by decide) (by decide)
  have hsum : (0 : ℝ) <
      54 * (-area y 2 4 12) +
      147 * (area y 1 5 7) +
      11 * (-area y 1 10 13) +
      33 * (area y 2 5 13) +
      420 * (area y 2 3 9) +
      415 * (area y 1 4 5) +
      12 * (area y 1 10 12) +
      140 * (-area y 1 4 9) +
      588 * (-area y 2 3 7) := by positivity
  norm_num [area] at hsum
  linarith only [hsum]

def mask653 : Nat := 0x6d0369108000348202058031006ff2100007f84040b807300840001ff10102e01cc00007fcdefebc07b20ffdbdfd79ef7400000b807300ffb807b20b80732003c007fa000003

theorem noUniform653 : ¬ ∃ y : Nat → ℝ, Realizes mask653 y := by
  rintro ⟨y, hy⟩
  have h0 : 0 < area y 0 5 6 := by
    have hb : sign mask653 0 5 6 = true := by decide +kernel
    simpa [hb] using hy 0 5 6 (by decide) (by decide) (by decide)
  have h1 : 0 < area y 1 4 11 := by
    have hb : sign mask653 1 4 11 = true := by decide +kernel
    simpa [hb] using hy 1 4 11 (by decide) (by decide) (by decide)
  have h2 : 0 < area y 1 5 7 := by
    have hb : sign mask653 1 5 7 = true := by decide +kernel
    simpa [hb] using hy 1 5 7 (by decide) (by decide) (by decide)
  have h3 : 0 < -area y 1 4 7 := by
    have hb : sign mask653 1 4 7 = false := by decide +kernel
    simpa [hb] using hy 1 4 7 (by decide) (by decide) (by decide)
  have h4 : 0 < area y 1 6 11 := by
    have hb : sign mask653 1 6 11 = true := by decide +kernel
    simpa [hb] using hy 1 6 11 (by decide) (by decide) (by decide)
  have h5 : 0 < -area y 0 8 11 := by
    have hb : sign mask653 0 8 11 = false := by decide +kernel
    simpa [hb] using hy 0 8 11 (by decide) (by decide) (by decide)
  have h6 : 0 < -area y 1 5 8 := by
    have hb : sign mask653 1 5 8 = false := by decide +kernel
    simpa [hb] using hy 1 5 8 (by decide) (by decide) (by decide)
  have hsum : (0 : ℝ) <
      216 * (area y 0 5 6) +
      12 * (area y 1 4 11) +
      15 * (area y 1 5 7) +
      20 * (-area y 1 4 7) +
      108 * (area y 1 6 11) +
      72 * (-area y 0 8 11) +
      198 * (-area y 1 5 8) := by positivity
  norm_num [area] at hsum
  linarith only [hsum]

def mask1144 : Nat := 0x2901785f8e903c700204200fff2fbffbd207de00ef9e03ffffef481f7801021007ff92078600408001ffefbc01df3c07ffe00000001ffeffbe7ffff8601fff03fff7ffffe000

theorem noUniform1144 : ¬ ∃ y : Nat → ℝ, Realizes mask1144 y := by
  rintro ⟨y, hy⟩
  have h0 : 0 < area y 3 10 13 := by
    have hb : sign mask1144 3 10 13 = true := by decide +kernel
    simpa [hb] using hy 3 10 13 (by decide) (by decide) (by decide)
  have h1 : 0 < area y 1 13 15 := by
    have hb : sign mask1144 1 13 15 = true := by decide +kernel
    simpa [hb] using hy 1 13 15 (by decide) (by decide) (by decide)
  have h2 : 0 < area y 1 7 13 := by
    have hb : sign mask1144 1 7 13 = true := by decide +kernel
    simpa [hb] using hy 1 7 13 (by decide) (by decide) (by decide)
  have h3 : 0 < area y 0 1 8 := by
    have hb : sign mask1144 0 1 8 = true := by decide +kernel
    simpa [hb] using hy 0 1 8 (by decide) (by decide) (by decide)
  have h4 : 0 < -area y 3 5 8 := by
    have hb : sign mask1144 3 5 8 = false := by decide +kernel
    simpa [hb] using hy 3 5 8 (by decide) (by decide) (by decide)
  have h5 : 0 < -area y 3 12 15 := by
    have hb : sign mask1144 3 12 15 = false := by decide +kernel
    simpa [hb] using hy 3 12 15 (by decide) (by decide) (by decide)
  have h6 : 0 < -area y 2 10 12 := by
    have hb : sign mask1144 2 10 12 = false := by decide +kernel
    simpa [hb] using hy 2 10 12 (by decide) (by decide) (by decide)
  have h7 : 0 < -area y 0 13 15 := by
    have hb : sign mask1144 0 13 15 = false := by decide +kernel
    simpa [hb] using hy 0 13 15 (by decide) (by decide) (by decide)
  have h8 : 0 < -area y 1 2 5 := by
    have hb : sign mask1144 1 2 5 = false := by decide +kernel
    simpa [hb] using hy 1 2 5 (by decide) (by decide) (by decide)
  have h9 : 0 < -area y 2 7 8 := by
    have hb : sign mask1144 2 7 8 = false := by decide +kernel
    simpa [hb] using hy 2 7 8 (by decide) (by decide) (by decide)
  have hsum : (0 : ℝ) <
      6 * (area y 3 10 13) +
      549 * (area y 1 13 15) +
      14 * (area y 1 7 13) +
      144 * (area y 0 1 8) +
      2 * (-area y 3 5 8) +
      4 * (-area y 3 12 15) +
      6 * (-area y 2 10 12) +
      504 * (-area y 0 13 15) +
      10 * (-area y 1 2 5) +
      28 * (-area y 2 7 8) := by positivity
  norm_num [area] at hsum
  linarith only [hsum]

end UniformSpacing
