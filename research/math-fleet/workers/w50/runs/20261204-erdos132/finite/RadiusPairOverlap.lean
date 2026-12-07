import ConcentricSpectrumOverlap

namespace Erdos132.RadiusPairOverlap

open Finset Real
open scoped Classical

noncomputable def squaredChord (r s angle : ℝ) : ℝ :=
  r^2+s^2-2*r*s*Real.cos angle

private theorem same_pair {r s u v : ℝ} (hr : 0<r) (hs : 0<s) (hu : 0<u) (hv : 0<v)
    (squares : r^2+s^2=u^2+v^2) (product : r*s=u*v) :
    (r=u ∧ s=v) ∨ (r=v ∧ s=u) := by
  have zero : (r+s-(u+v))*(r+s+(u+v))=0 := by nlinarith only [squares,product]
  have sum : r+s=u+v := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
    (ne_of_gt (by linarith only [hr,hs,hu,hv])))
  have root : (r-u)*(r-v)=0 := by
    calc
      (r-u)*(r-v) = r^2-r*(u+v)+u*v := by ring
      _ = 0 := by rw [←sum,←product]; ring
  rcases mul_eq_zero.mp root with left|right
  · left
    exact ⟨sub_eq_zero.mp left,by linarith only [left,sum]⟩
  · right
    exact ⟨sub_eq_zero.mp right,by linarith only [right,sum]⟩

/-- Two distinct unordered positive radius pairs induce a nonidentity
affine cosine law on their common squared chord lengths. -/
theorem cosine_law {r s u v : ℝ} (hr : 0<r) (hs : 0<s) (hu : 0<u) (hv : 0<v)
    (different : ¬((r=u ∧ s=v) ∨ (r=v ∧ s=u))) :
    ∃ a b : ℝ, 0<b ∧ (a≠0 ∨ b≠1) ∧ ∀ x y : ℝ,
      squaredChord r s x=squaredChord u v y → Real.cos y=a+b*Real.cos x := by
  let a := (u^2+v^2-r^2-s^2)/(2*u*v)
  let b := (r*s)/(u*v)
  have uv : u*v≠0 := mul_ne_zero hu.ne' hv.ne'
  have den : 2*u*v≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hu.ne') hv.ne'
  refine ⟨a,b,div_pos (mul_pos hr hs) (mul_pos hu hv),?_,?_⟩
  · by_contra! both
    obtain ⟨eqA,eqB⟩ := both
    have zero : u^2+v^2-r^2-s^2=0 :=
      (div_eq_zero_iff.mp eqA).resolve_right den
    have prod : r*s=u*v := by
      have temp := (div_eq_iff uv).mp eqB
      simpa only [one_mul] using temp
    exact different (same_pair hr hs hu hv (by linarith only [zero]) prod)
  · intro x y eq
    dsimp only [squaredChord] at eq
    dsimp only [a,b]
    have divR : (r*s)/(u*v)=(2*r*s)/(2*u*v) := by
      apply (div_eq_div_iff uv den).mpr
      ring
    rw [divR,div_mul_eq_mul_div,←add_div]
    apply (eq_div_iff den).mpr
    linear_combination eq

/-- Uniform cubic overlap for the two ordered principal-angle
representations of common squared chords. -/
theorem sorted {r s u v : ℝ} (hr : 0<r) (hs : 0<s) (hu : 0<u) (hv : 0<v)
    (different : ¬((r=u ∧ s=v) ∨ (r=v ∧ s=u)))
    (X Y V : Finset ℝ) (g M : ℕ) (x y : ℕ → ℝ)
    (xbox : ∀ i, i≤g → x i∈Set.Icc 0 π) (ybox : ∀ i, i≤g → y i∈Set.Icc 0 π)
    (xin : ∀ i, i<g → x i<x (i+1)) (yin : ∀ i, i<g → y i<y (i+1))
    (xinj : Set.InjOn x (range g : Set ℕ)) (yinj : Set.InjOn y (range g : Set ℕ))
    (distance : ∀ i, i≤g → squaredChord r s (x i)=squaredChord u v (y i))
    (xm : X.card≤M) (ym : Y.card≤M) (small : g≤M)
    (Xmem : ∀ w∈V, ∀ i, i≤g → x i+w∈X) (Ymem : ∀ w∈V, ∀ i, i≤g → y i+w∈Y) :
    g^3*V.card^2≤100*M^4 := by
  obtain ⟨a,b,positive,nonidentity,law⟩ := cosine_law hr hs hu hv different
  exact Erdos132.ConcentricSpectrumOverlap.sorted_overlap X Y V g M x y a b positive
    nonidentity xbox ybox xin yin xinj yinj (fun i hi => law _ _ (distance i hi))
    xm ym small Xmem Ymem

end Erdos132.RadiusPairOverlap
#print axioms Erdos132.RadiusPairOverlap.cosine_law
#print axioms Erdos132.RadiusPairOverlap.sorted
