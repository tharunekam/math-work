module

prelude
public import SmoothDilationRatios

@[expose] public section
namespace Erdos41.CommonSmoothBrackets
open SmoothDilationRatios

structure Bracket (d W l h : ℕ) : Prop where
  lower : l≤d*W
  upper : d*W≤h
  lowError : 24*(d*W)≤24*l+W
  highError : 24*h≤24*(d*W)+W

private theorem scale {d W l h : ℕ} (br : Bracket d W l h) (s : ℕ) :
    Bracket d (W*s) (l*s) (h*s) := by
  obtain ⟨x,y,e,f⟩ := br
  have X := Nat.mul_le_mul_right s x
  have Y := Nat.mul_le_mul_right s y
  have E := Nat.mul_le_mul_right s e
  have F := Nat.mul_le_mul_right s f
  constructor <;> nlinarith only [X,Y,E,F]

private theorem one (d : ℕ) (dp : 0<d) :
    ∃W l h : ℕ,Smooth W ∧ Smooth l ∧ Smooth h ∧ Bracket d W l h := by
  have dr : (1:ℝ)≤d := by exact_mod_cast dp
  obtain ⟨a,b,sa,sb,al,au⟩ := between ((d:ℝ)-1/24) d (by linarith) (by linarith)
  obtain ⟨p,q,sp,sq,pl,pu⟩ := between (d:ℝ) ((d:ℝ)+1/24) (by linarith) (by linarith)
  have br : (0:ℝ)<b := by exact_mod_cast smooth_pos sb
  have qr : (0:ℝ)<q := by exact_mod_cast smooth_pos sq
  have low := (lt_div_iff₀ br).mp al
  have le := (div_lt_iff₀ br).mp au
  have hi := (lt_div_iff₀ qr).mp pl
  have up := (div_lt_iff₀ qr).mp pu
  have x : a≤d*b := by exact_mod_cast le.le
  have y : d*q≤p := by exact_mod_cast hi.le
  have er : 24*(d*b)≤24*a+b := by
    exact_mod_cast (show 24*((d:ℝ)*b)≤24*(a:ℝ)+(b:ℝ) by linarith)
  have fr : 24*p≤24*(d*q)+q := by
    exact_mod_cast (show 24*(p:ℝ)≤24*((d:ℝ)*q)+(q:ℝ) by linarith)
  refine ⟨b*q,a*q,p*b,smooth_mul sb sq,smooth_mul sa sq,smooth_mul sp sb,?_⟩
  have X := Nat.mul_le_mul_right q x
  have Y := Nat.mul_le_mul_right b y
  have E := Nat.mul_le_mul_right q er
  have F := Nat.mul_le_mul_right b fr
  constructor <;> nlinarith only [X,Y,E,F]

/-- One smooth denominator simultaneously brackets every integer d≤D by
smooth numerators within W/24 of dW. -/
theorem simultaneous (D : ℕ) :
    ∃W : ℕ,Smooth W ∧ ∀d : ℕ,0<d → d≤D → ∃l h : ℕ,Smooth l ∧ Smooth h ∧ Bracket d W l h := by
  induction D with
  | zero => exact ⟨1,⟨0,0,by decide⟩,fun d dp dz => False.elim (by omega)⟩
  | succ D ih =>
    obtain ⟨W,sw,old⟩ := ih
    obtain ⟨V,l,h,sv,sl,sh,bounds⟩ := one (D+1) (by omega)
    refine ⟨W*V,smooth_mul sw sv,?_⟩
    intro d dp de
    by_cases eq : d=D+1
    · subst d
      exact ⟨l*W,h*W,smooth_mul sl sw,smooth_mul sh sw,by
        simpa only [Nat.mul_comm V W] using scale bounds W⟩
    · obtain ⟨a,b,sa,sb,br⟩ := old d dp (by omega)
      exact ⟨a*V,b*V,smooth_mul sa sv,smooth_mul sb sv,scale br V⟩

end Erdos41.CommonSmoothBrackets
#print axioms Erdos41.CommonSmoothBrackets.simultaneous
