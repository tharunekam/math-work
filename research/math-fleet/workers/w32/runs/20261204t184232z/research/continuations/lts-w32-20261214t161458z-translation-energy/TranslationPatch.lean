import FormalConjectures.ErdosProblems.«661»

namespace W32TranslationPatch

def norm (x y : ℤ) : ℤ := x^2-x*y+y^2

theorem patch_norm (q i j : ℤ) :
    norm (2-q^2+i*(2*q^2-q)+j*(2*q^2-2*q))
      (3*q-q^2+i*(q^2-2*q)+j*(q^2-4*q)) =
    (q^2-q+1)*(q^2-2*q+4)+3*q^2*
      (q^2*(i+j)*(i+j-1)-q*(i+2*j)*(i+j-1)
        +(i+2*j)^2-3*(i+2*j)+2*(i+j)) := by
  unfold norm
  ring

theorem patch_det (q : ℤ) :
    (2*q^2-q)*(q^2-4*q)-(q^2-2*q)*(2*q^2-2*q) = -3*q^3 := by
  ring

theorem leading_factor (s u : ℤ) :
    s*(s-1)-u*(u-1) = (s-u)*(s+u-1) := by ring

theorem constant_factor (h k : ℤ) :
    (h^2-3*h)-(k^2-3*k) = (h-k)*(h+k-3) := by ring

theorem mirrored_constant (s h k : ℤ) (he : s*h+s*k-h=0) :
    s^2*((h^2-3*h+2*s)-(k^2-3*k+2*(1-s))) =
      (s-h)*(2*s-1)*(2*s-h) := by
  calc
    _ = (s-h)*(2*s-1)*(2*s-h)+(s*h+s*k-h)*(s*h-s*k+3*s-h) := by ring
    _ = _ := by rw [he, zero_mul, add_zero]

theorem same_level_middle (s h k : ℤ) (hs : s ≠ 1)
    (he : h*(s-1)=k*(s-1)) : h=k := by
  have h0 : (h-k)*(s-1)=0 := by
    rw [sub_mul,he,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hs))

end W32TranslationPatch

namespace W32TranslationWitness

def A : Finset (ℤ × ℤ) := {(2,-1),(86,20),(93,34),(177,55),(0,0),(7,0),(0,7)}
def B : Finset (ℤ × ℤ) := {(-45,-29),(39,-8),(46,6),(130,27),(14,0),(0,14),(7,7)}
def sq (a b : ℤ × ℤ) : ℤ := W32TranslationPatch.norm (a.1-b.1) (a.2-b.2)
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)

theorem exact_palette : A.card=7 ∧ B.card=7 ∧ Disjoint A B ∧ labels.card=33 := by decide

theorem exact_edges :
    ((A.product B).filter (fun z => sq z.1 z.2=1677)).card=8 ∧
    ((A.product B).filter (fun z => sq z.1 z.2 % 7=0)).card=33 := by decide

theorem primitive : (49:ℤ)∈labels ∧ (1236:ℤ)∈labels ∧ Nat.gcd 49 1236=1 := by decide

end W32TranslationWitness
