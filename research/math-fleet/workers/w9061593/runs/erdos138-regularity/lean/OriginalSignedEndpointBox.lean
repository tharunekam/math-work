import OriginalFourierCubeIntegrand
import BoxCoordinatePermutation

namespace E138Regularity.Higher

open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

noncomputable def physicalMask {I:Type*} [Fintype I] [DecidableEq I] {m:ℕ}
    (e:Fin m≃I) : (Fin m→Bool)≃Finset I where
  toFun v:=univ.filter (fun i=>v (e.symm i))
  invFun U:=fun j=>decide (e j∈U)
  left_inv:=by intro v;funext j;simp
  right_inv:=by intro U;ext i;simp

private theorem physical_mask_mem {I:Type*} [Fintype I] [DecidableEq I] {m:ℕ}
    (e:Fin m≃I) (v:Fin m→Bool) (i:I) : i∈physicalMask e v ↔ v (e.symm i)=true := by
  classical
  simp [physicalMask]

noncomputable def orientVertex {m:ℕ} (v:Fin m→Bool) (z:ℂ) : ℂ :=
  ((fun z:ℂ=>conj z)^[lowerVertexCount v]) z

private theorem orientation_cancels (n:ℕ) (z:ℂ) :
    ((fun z:ℂ=>conj z)^[n]) (((fun z:ℂ=>conj z)^[n]) z)=z := by
  have commute (m:ℕ) (x:ℂ) : ((fun z:ℂ=>conj z)^[m]) (conj x)=
      conj (((fun z:ℂ=>conj z)^[m]) x) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih]
  induction n with
  | zero=>rfl
  | succ n ih => simp only [Function.iterate_succ_apply',commute,Complex.conj_conj,ih]

/-- Reindex all actual subset vertices as Boolean masks and insert exactly
the conjugations required by the signed box reflection inequality. -/
theorem original_product_as_signed_box {I G:Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid G] {m:ℕ} (e:Fin m≃I) (R:Finset I→G→ℂ) (l r:I→G) :
    (∏ U:Finset I,R U (∑i,if i∈U then r i else l i)) =
      boxVertexProduct (fun v z=>orientVertex v (R (physicalMask e v) (∑i,z i)))
          (fun i=>l (e i)) (fun i=>r (e i)) := by
  classical
  have coord (v:Fin m→Bool) :
      (∑j,endpointTuple v (fun j=>l (e j)) (fun j=>r (e j)) j)=
        ∑i,if i∈physicalMask e v then r i else l i := by
    have h:=e.sum_comp (fun i=>if i∈physicalMask e v then r i else l i)
    simpa only [endpointTuple,physical_mask_mem,Equiv.symm_apply_apply] using h
  unfold boxVertexProduct
  rw [signed_product_as_univ]
  rw [←(physicalMask e).prod_comp (fun U=>R U (∑i,if i∈U then r i else l i))]
  apply prod_congr rfl
  intro v _
  rw [coord]
  exact (orientation_cancels (lowerVertexCount v) _).symm

/-- The actual two-point Fourier square is precisely the signed endpoint
box product for a family of original polynomial twists. Its degree and
vertex functions are chosen uniformly in all endpoint samples. -/
theorem genuine_fourier_signed_box {p n:ℕ} [Fact p.Prime] (size:n+1<p)
    (c:Finset (Fin n)→ZMod p) (f:ZMod p→ℝ) (χ:AddChar (ZMod p) ℂ) :
    ∃ P : Finset (Option (Fin n))→(ZMod p)[X], (∀ U,(P U).natDegree≤n+1) ∧
    ∀ (a q:ZMod p) (b:Fin n→ZMod p) (l r:Option (Fin n)→ZMod p),
      let x:=a+q*∑i,l i;
      let y:=q*(r none-l none);
      let h (j:Fin n):=b j+q*(r (some j)-l (some j));
      let μ:=∑ S:Finset (Fin n),c S*∏i∈S,h i;
      let s (U:Finset (Option (Fin n))) (t:ZMod p):=a+(∑i∈U,Option.elim i 0 b)+q*t;
      let R (U:Finset (Option (Fin n))) (t:ZMod p):=(f (s U t):ℂ)*χ ((P U).eval (s U t));
      let e:=finSuccEquiv' (0:Fin (n+1));
      frequencyIntegrand f μ χ h x*conj (frequencyIntegrand f μ χ h (x+y)) =
        boxVertexProduct (fun v z=>orientVertex v (R (physicalMask e v) (∑i,z i)))
          (fun i=>l (e i)) (fun i=>r (e i)) := by
  classical
  obtain ⟨P,degree,orig⟩:=recentered_fourier_corners size c f χ
  refine ⟨P,degree,?_⟩
  intro a q b l r
  dsimp only
  apply (orig a q b l r).trans
  exact original_product_as_signed_box (finSuccEquiv' (0:Fin (n+1)))
    (fun U t=>(f (a+(∑i∈U,Option.elim i 0 b)+q*t):ℂ)*
      χ ((P U).eval (a+(∑i∈U,Option.elim i 0 b)+q*t))) l r

end E138Regularity.Higher
