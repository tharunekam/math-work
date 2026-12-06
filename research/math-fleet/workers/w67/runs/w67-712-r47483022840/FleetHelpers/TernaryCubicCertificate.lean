import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FleetHelpers.TernaryCubicCertificate

structure Form where
  c000 : ℤ
  c001 : ℤ
  c002 : ℤ
  c011 : ℤ
  c012 : ℤ
  c022 : ℤ
  c111 : ℤ
  c112 : ℤ
  c122 : ℤ
  c222 : ℤ

def value (f : Form) (x y z : ℝ) : ℝ :=
  1*(f.c000 : ℝ)*x*x*x +
  3*(f.c001 : ℝ)*x*x*y +
  3*(f.c002 : ℝ)*x*x*z +
  3*(f.c011 : ℝ)*x*y*y +
  6*(f.c012 : ℝ)*x*y*z +
  3*(f.c022 : ℝ)*x*z*z +
  1*(f.c111 : ℝ)*y*y*y +
  3*(f.c112 : ℝ)*y*y*z +
  3*(f.c122 : ℝ)*y*z*z +
  1*(f.c222 : ℝ)*z*z*z

def Nonnegative (f : Form) : Prop := ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ value f x y z

def positiveCoefficients (f : Form) : Bool := decide (
  0 ≤ f.c000 ∧ 0 ≤ f.c001 ∧ 0 ≤ f.c002 ∧ 0 ≤ f.c011 ∧ 0 ≤ f.c012 ∧ 0 ≤ f.c022 ∧ 0 ≤ f.c111 ∧ 0 ≤ f.c112 ∧ 0 ≤ f.c122 ∧ 0 ≤ f.c222)

private theorem coefficients_sound (f : Form) (yes : positiveCoefficients f = true) : Nonnegative f := by
  unfold positiveCoefficients at yes
  have h := of_decide_eq_true yes
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have r0 : (0 : ℝ) ≤ f.c000 := by exact_mod_cast h0
  have r1 : (0 : ℝ) ≤ f.c001 := by exact_mod_cast h1
  have r2 : (0 : ℝ) ≤ f.c002 := by exact_mod_cast h2
  have r3 : (0 : ℝ) ≤ f.c011 := by exact_mod_cast h3
  have r4 : (0 : ℝ) ≤ f.c012 := by exact_mod_cast h4
  have r5 : (0 : ℝ) ≤ f.c022 := by exact_mod_cast h5
  have r6 : (0 : ℝ) ≤ f.c111 := by exact_mod_cast h6
  have r7 : (0 : ℝ) ≤ f.c112 := by exact_mod_cast h7
  have r8 : (0 : ℝ) ≤ f.c122 := by exact_mod_cast h8
  have r9 : (0 : ℝ) ≤ f.c222 := by exact_mod_cast h9
  intro x y z hx hy hz
  unfold value
  positivity

def midA (f : Form) : Form :=
  ⟨8*f.c000,
   4*f.c000+4*f.c001,
   4*f.c000+4*f.c002,
   2*f.c000+4*f.c001+2*f.c011,
   2*f.c000+2*f.c002+2*f.c001+2*f.c012,
   2*f.c000+4*f.c002+2*f.c022,
   f.c000+3*f.c001+3*f.c011+f.c111,
   f.c000+f.c002+2*f.c001+2*f.c012+f.c011+f.c112,
   f.c000+2*f.c002+f.c022+f.c001+2*f.c012+f.c122,
   f.c000+3*f.c002+3*f.c022+f.c222⟩

private theorem midA_value (f : Form) (x y z : ℝ) :
    value (midA f) x y z = value f (2*x+y+z) y z := by
  unfold value midA
  push_cast
  ring

def midB (f : Form) : Form :=
  ⟨f.c000+3*f.c001+3*f.c011+f.c111,
   2*f.c001+4*f.c011+2*f.c111,
   f.c001+f.c002+2*f.c011+2*f.c012+f.c111+f.c112,
   4*f.c011+4*f.c111,
   2*f.c011+2*f.c012+2*f.c111+2*f.c112,
   f.c011+2*f.c012+f.c022+f.c111+2*f.c112+f.c122,
   8*f.c111,
   4*f.c111+4*f.c112,
   2*f.c111+4*f.c112+2*f.c122,
   f.c111+3*f.c112+3*f.c122+f.c222⟩

private theorem midB_value (f : Form) (x y z : ℝ) :
    value (midB f) x y z = value f x (x+2*y+z) z := by
  unfold value midB
  push_cast
  ring

def midC (f : Form) : Form :=
  ⟨f.c000+3*f.c002+3*f.c022+f.c222,
   f.c001+f.c002+2*f.c012+2*f.c022+f.c122+f.c222,
   2*f.c002+4*f.c022+2*f.c222,
   f.c011+2*f.c012+f.c022+f.c112+2*f.c122+f.c222,
   2*f.c012+2*f.c022+2*f.c122+2*f.c222,
   4*f.c022+4*f.c222,
   f.c111+3*f.c112+3*f.c122+f.c222,
   2*f.c112+4*f.c122+2*f.c222,
   4*f.c122+4*f.c222,
   8*f.c222⟩

private theorem midC_value (f : Form) (x y z : ℝ) :
    value (midC f) x y z = value f x y (x+y+2*z) := by
  unfold value midC
  push_cast
  ring

def midCentre (f : Form) : Form :=
  ⟨f.c000+3*f.c001+3*f.c011+f.c111,
   f.c001+f.c002+2*f.c011+2*f.c012+f.c111+f.c112,
   f.c000+f.c002+2*f.c001+2*f.c012+f.c011+f.c112,
   f.c011+2*f.c012+f.c022+f.c111+2*f.c112+f.c122,
   f.c001+2*f.c012+f.c002+f.c022+f.c011+f.c112+f.c122,
   f.c000+2*f.c002+f.c022+f.c001+2*f.c012+f.c122,
   f.c111+3*f.c112+3*f.c122+f.c222,
   f.c011+f.c112+2*f.c012+2*f.c122+f.c022+f.c222,
   f.c001+2*f.c012+f.c122+f.c002+2*f.c022+f.c222,
   f.c000+3*f.c002+3*f.c022+f.c222⟩

private theorem midCentre_value (f : Form) (x y z : ℝ) :
    value (midCentre f) x y z = value f (x+z) (x+y) (y+z) := by
  unfold value midCentre
  push_cast
  ring

def initialA (f : Form) : Form :=
  ⟨f.c000,
   f.c001,
   2*f.c001+13*f.c002,
   f.c011,
   2*f.c011+13*f.c012,
   4*f.c011+52*f.c012+169*f.c022,
   f.c111,
   2*f.c111+13*f.c112,
   4*f.c111+52*f.c112+169*f.c122,
   8*f.c111+156*f.c112+1014*f.c122+2197*f.c222⟩

private theorem initialA_value (f : Form) (x y z : ℝ) :
    value (initialA f) x y z = value f x (y+2*z) (13*z) := by
  unfold value initialA
  push_cast
  ring

def initialB (f : Form) : Form :=
  ⟨8*f.c111+156*f.c112+1014*f.c122+2197*f.c222,
   4*f.c011+52*f.c012+169*f.c022,
   8*f.c011+52*f.c112+104*f.c012+676*f.c122+338*f.c022+2197*f.c222,
   2*f.c001+13*f.c002,
   4*f.c001+26*f.c012+26*f.c002+169*f.c022,
   8*f.c001+104*f.c012+338*f.c122+52*f.c002+676*f.c022+2197*f.c222,
   f.c000,
   2*f.c000+13*f.c002,
   4*f.c000+52*f.c002+169*f.c022,
   8*f.c000+156*f.c002+1014*f.c022+2197*f.c222⟩

private theorem initialB_value (f : Form) (x y z : ℝ) :
    value (initialB f) x y z = value f (y+2*z) (2*x) (13*x+13*z) := by
  unfold value initialB
  push_cast
  ring

def initialC (f : Form) : Form :=
  ⟨8*f.c111+156*f.c112+1014*f.c122+2197*f.c222,
   8*f.c011+52*f.c112+104*f.c012+676*f.c122+338*f.c022+2197*f.c222,
   4*f.c112+52*f.c122+169*f.c222,
   8*f.c001+104*f.c012+338*f.c122+52*f.c002+676*f.c022+2197*f.c222,
   4*f.c012+26*f.c122+26*f.c022+169*f.c222,
   2*f.c122+13*f.c222,
   8*f.c000+156*f.c002+1014*f.c022+2197*f.c222,
   4*f.c002+52*f.c022+169*f.c222,
   2*f.c022+13*f.c222,
   f.c222⟩

private theorem initialC_value (f : Form) (x y z : ℝ) :
    value (initialC f) x y z = value f (2*y) (2*x) (13*x+13*y+z) := by
  unfold value initialC
  push_cast
  ring


private theorem mid_cover (f : Form) (ha : Nonnegative (midA f)) (hb : Nonnegative (midB f))
    (hc : Nonnegative (midC f)) (hm : Nonnegative (midCentre f)) : Nonnegative f := by
  intro x y z hx hy hz
  by_cases a : y+z ≤ x
  · have h := ha ((x-y-z)/2) y z (by linarith only [a]) hy hz
    rwa [midA_value,show 2*((x-y-z)/2)+y+z=x by ring] at h
  by_cases b : x+z ≤ y
  · have h := hb x ((y-x-z)/2) z hx (by linarith only [b]) hz
    rwa [midB_value,show x+2*((y-x-z)/2)+z=y by ring] at h
  by_cases c : x+y ≤ z
  · have h := hc x y ((z-x-y)/2) hx hy (by linarith only [c])
    rwa [midC_value,show x+y+2*((z-x-y)/2)=z by ring] at h
  have h := hm ((x+y-z)/2) ((y+z-x)/2) ((x+z-y)/2)
    (by linarith only [c]) (by linarith only [a]) (by linarith only [b])
  rwa [midCentre_value,show (x+y-z)/2+(x+z-y)/2=x by ring,
    show (x+y-z)/2+(y+z-x)/2=y by ring,show (y+z-x)/2+(x+z-y)/2=z by ring] at h

private theorem initial_cover (f : Form) (ha : Nonnegative (initialA f))
    (hb : Nonnegative (initialB f)) (hc : Nonnegative (initialC f)) : Nonnegative f := by
  intro x y z hx hy hz
  by_cases a : 2*z ≤ 13*y
  · have h := ha x (y-2*z/13) (z/13) hx (by linarith only [a]) (by positivity)
    rwa [initialA_value,show y-2*z/13+2*(z/13)=y by ring,show 13*(z/13)=z by ring] at h
  by_cases b : 2*z ≤ 13*(x+y)
  · have h := hb (y/2) (x-2*(z/13-y/2)) (z/13-y/2)
      (by positivity) (by linarith only [b]) (by linarith only [a])
    rwa [initialB_value,show x-2*(z/13-y/2)+2*(z/13-y/2)=x by ring,
      show 2*(y/2)=y by ring,show 13*(y/2)+13*(z/13-y/2)=z by ring] at h
  have h := hc (y/2) (x/2) (z-13*(y/2)-13*(x/2))
    (by positivity) (by positivity) (by linarith only [b])
  rwa [initialC_value,show 2*(x/2)=x by ring,show 2*(y/2)=y by ring,
    show 13*(y/2)+13*(x/2)+(z-13*(y/2)-13*(x/2))=z by ring] at h

def check : ℕ → Form → Bool
  | 0,f => positiveCoefficients f
  | n+1,f => positiveCoefficients f || (check n (midA f) &&
      (check n (midB f) && (check n (midC f) && check n (midCentre f))))

theorem check_sound (n : ℕ) (f : Form) (yes : check n f = true) : Nonnegative f := by
  induction n generalizing f with
  | zero => exact coefficients_sound f yes
  | succ n ih =>
    simp only [check,Bool.or_eq_true_iff,Bool.and_eq_true_iff] at yes
    rcases yes with h | ⟨a,b,c,e⟩
    · exact coefficients_sound f h
    · exact mid_cover f (ih _ a) (ih _ b) (ih _ c) (ih _ e)

def certified (n : ℕ) (f : Form) :=
  check n (initialA f) && (check n (initialB f) && check n (initialC f))

theorem certified_sound (n : ℕ) (f : Form) (yes : certified n f = true) : Nonnegative f := by
  simp only [certified,Bool.and_eq_true_iff] at yes
  exact initial_cover f (check_sound _ _ yes.1) (check_sound _ _ yes.2.1) (check_sound _ _ yes.2.2)

end FleetHelpers.TernaryCubicCertificate
