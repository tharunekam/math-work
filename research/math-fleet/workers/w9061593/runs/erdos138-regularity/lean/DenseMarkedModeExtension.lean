import CubicInverseCore

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

/-- Collision-weighted control of the modal error implies one-sample control
under the actual marginal; no positive lower bound on its point masses enters. -/
theorem single_mark_error_from_pair_mass {I:Type*} [Fintype I] [Nonempty I]
    (w e:I→ℝ) (ne:∀ i,0≤e i) (be:∀ i,e i≤1) :
    (𝔼 i:I,w i*e i)^2≤𝔼 i:I,(w i)^2*e i := by
  calc
    _ ≤ 𝔼 i:I,(w i*e i)^2 := real_expect_square _
    _ ≤ _ := Finset.expect_le_expect (s:=Finset.univ) (fun i _=>by
      have b:=mul_le_mul_of_nonneg_left (be i) (ne i)
      rw [mul_one] at b
      rw [mul_pow,pow_two (e i)]
      exact mul_le_mul_of_nonneg_left b (sq_nonneg _))

private theorem dense_triple_translates {G:Type*} [AddCommGroup G] [Fintype G]
    (A:Finset G) [DecidableEq G]
    (dense:(𝔼 x:G,if x∈A then (0:ℝ) else 1)<1/3) (s t:G) :
    ∃ x,x∈A ∧ x+s∈A ∧ x+s+t∈A := by
  classical
  let bad:=fun x:G=>if x∈A then (0:ℝ) else 1
  have shift (d:G) : (𝔼 x:G,bad (x+d))=𝔼 x:G,bad x :=
    Fintype.expect_equiv (Equiv.addRight d) _ _ (fun _=>rfl)
  by_contra h
  have each (x:G) : (1:ℝ)≤bad x+bad (x+s)+bad (x+(s+t)) := by
    by_cases a:x∈A <;> by_cases b:x+s∈A <;> by_cases c:x+(s+t)∈A <;> norm_num [bad,a,b,c]
    exact h ⟨x,a,b,by simpa only [add_assoc] using c⟩
  have q : (1 : ℝ) ≤ (𝔼 x : G, (bad x + bad (x+s) + bad (x+(s+t)))) := by
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s:=Finset.univ) (fun x _=>each x)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,shift,shift] at q
  change (𝔼 x:G,bad x)<1/3 at dense
  linarith

/-- True four-edge consistency on more than two thirds of all displacements
extends the modal increment to an additive law on the entire input group. -/
theorem dense_derivative_mode_extension {G H:Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H]
    (A:Finset G) (g:G→H) (h0:0∈A) (zero:g 0=0)
    (dense:(𝔼 x:G,if x∈A then (0:ℝ) else 1)<1/3)
    (quad:∀ a∈A,∀ b∈A,∀ c∈A,∀ d∈A,a + b = c + d → g a + g b = g c + g d) :
    ∃ L:G→+H,∀ x∈A,L x=g x := by
  classical
  have pair (s:G) : ∃ a,a∈A ∧ a+s∈A := by
    obtain ⟨a,ha,has,_⟩:=dense_triple_translates A dense s 0
    exact ⟨a,ha,has⟩
  choose anchor ha hs using pair
  let f:=fun s:G=>g (anchor s+s)-g (anchor s)
  have diff (s x:G) (hx:x∈A) (hxs:x+s∈A) : f s=g (x+s)-g x := by
    have eq:=quad (anchor s+s) (hs s) x hx (x+s) hxs (anchor s) (ha s) (by abel)
    dsimp [f]
    calc
      g (anchor s+s)-g (anchor s)=
          (g (anchor s+s)+g x)-g (anchor s)-g x := by abel
      _ = _ := by rw [eq] <;> abel
  have hf0:f 0=0 := by simp [f]
  have hf (s t:G) : f (s+t)=f s+f t := by
    obtain ⟨x,hx,hxs,hxst⟩:=dense_triple_translates A dense s t
    have last:x+(s+t)∈A:=by simpa only [add_assoc] using hxst
    rw [diff (s+t) x hx last,diff s x hx hxs,diff t (x+s) hxs hxst,add_assoc x s t]
    abel
  let L:G→+H:={toFun:=f,map_zero':=hf0,map_add':=hf}
  refine ⟨L,?_⟩
  intro x hx
  change f x=g x
  simpa only [zero_add,zero,sub_zero] using diff x 0 h0 (by simpa using hx)

end E138Regularity.Higher
