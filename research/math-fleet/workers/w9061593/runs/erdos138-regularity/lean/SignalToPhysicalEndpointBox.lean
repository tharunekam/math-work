import AuthenticBoxSamplingLaw

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

noncomputable def physicalFrequency {p n:ℕ} (c:Finset (Fin n)→ZMod p) (h:Fin n→ZMod p) : ZMod p :=
  ∑ S:Finset (Fin n),c S*∏i∈S,h i

noncomputable def localizedTwist {p n:ℕ} {I:Type*}
    (P:Finset (Option (Fin n))→(ZMod p)[X]) (f:ZMod p→ℝ) (χ:AddChar (ZMod p) ℂ)
    (q t:ZMod p) (b:Fin n→ZMod p) (sample:I→ZMod p)
    (v:Fin (n+1)→Bool) (s:Fin (n+1)→I) : ℂ :=
  let U:=physicalMask (finSuccEquiv' (0:Fin (n+1))) v
  let x:=t+(∑i∈U,Option.elim i 0 b)+q*∑i,sample (s i)
  orientVertex v ((f x:ℂ)*χ ((P U).eval x))

private theorem map_box_samples {A B:Type*} {m:ℕ} (u:A→B)
    (F:(Fin m→Bool)→(Fin m→B)→ℂ) (l r:Fin m→A) :
    boxVertexProduct (fun v s=>F v (fun i=>u (s i))) l r=
      boxVertexProduct F (fun i=>u (l i)) (fun i=>u (r i)) := by
  unfold boxVertexProduct
  apply congrArg (signedVertexProduct m)
  funext v
  apply congrArg (F v)
  funext i
  cases h:v i <;> simp [endpointTuple,h]

private theorem swap_two_heights {G I:Type*} [Fintype G] [Fintype I]
    (F:G→I→I→ℂ) :
    (𝔼 t:G,𝔼 a:I,𝔼 b:I,F t a b)=𝔼 a:I,𝔼 b:I,𝔼 t:G,F t a b := by
  rw [Finset.expect_comm univ univ (fun t a=>𝔼 b:I,F t a b)]
  apply expect_congr rfl
  intro a _
  exact Finset.expect_comm _ _ _

/-- Genuine mean squared Fourier signal on a common-step frequency box
gives a signed endpoint box on the original real input, averaged over
physical translates. The polynomial list is uniform in all its samples. -/
theorem signal_to_physical_box {p n L:ℕ} [Fact p.Prime] (size:n+1<p) (side:0<L)
    (c:Finset (Fin n)→ZMod p) (f:ZMod p→ℝ) (χ:AddChar (ZMod p) ℂ)
    (b:Fin n→ZMod p) (q:ZMod p) {β:ℝ}
    (signal:β≤𝔼 j:Fin n→Fin L,
      let h (i:Fin n):=b i+q*((j i).val:ZMod p)
      Complex.normSq (𝔼 x:ZMod p,frequencyIntegrand f (physicalFrequency c h) χ h x)) :
    ∃ P:Finset (Option (Fin n))→(ZMod p)[X], (∀ U,(P U).natDegree≤n+1) ∧
      β≤(4:ℝ)^n*(𝔼 t:ZMod p,endpointBoxAverage
        (localizedTwist P f χ q t b (fun j:Fin (2*L)=>(j.val:ZMod p)))).re := by
  classical
  let E:=Fin (2*L)
  let W:=Fin n→E×E
  let embed (a:E):ZMod p:=a.val
  let e:=finSuccEquiv' (0:Fin (n+1))
  let H (w:W) (i:Fin n):=b i+q*(embed (w i).2-embed (w i).1)
  let A (h:Fin n→ZMod p) (x:ZMod p):=frequencyIntegrand f (physicalFrequency c h) χ h x
  let val (w:W) (t:ZMod p) (a d:E):=A (H w) (t+q*embed a)*conj (A (H w) (t+q*embed d))
  obtain ⟨P,degree,point⟩:=square_translate_as_signed_box size c f χ
  let F (t:ZMod p):=localizedTwist P f χ q t b embed
  let B (t:ZMod p) (z:(Fin (n+1)→E)×(Fin (n+1)→E)):=boxVertexProduct (F t) z.1 z.2
  have pair (w:W) (a d:E) :
      (𝔼 t:ZMod p,val w t a d)=𝔼 t:ZMod p,B t (endpointLayout e (w,(a,d))) := by
    let l (i:Option (Fin n)):=Option.elim i (embed a) (fun j=>embed (w j).1)
    let r (i:Option (Fin n)):=Option.elim i (embed d) (fun j=>embed (w j).2)
    apply (point q b l r).trans
    apply expect_congr rfl
    intro t _
    let G:=localizedTwist P f χ q t b (fun z:ZMod p=>z)
    let z:=endpointLayout e (w,(a,d))
    have ll : (fun i=>embed (z.1 i))=(fun i=>l (e i)) := by
      funext i
      cases he:e i <;> simp [z,endpointLayout,l,he]
    have rr : (fun i=>embed (z.2 i))=(fun i=>r (e i)) := by
      funext i
      cases he:e i <;> simp [z,endpointLayout,r,he]
    have cv:=map_box_samples embed G z.1 z.2
    rw [ll,rr] at cv
    exact cv.symm
  have connection :
      (𝔼 w:W,𝔼 t:ZMod p,𝔼 a:E,𝔼 d:E,val w t a d)=𝔼 t:ZMod p,endpointBoxAverage (F t) := by
    calc
      _ = 𝔼 w:W,𝔼 a:E,𝔼 d:E,𝔼 t:ZMod p,val w t a d :=
        expect_congr rfl (fun w _=>swap_two_heights (val w))
      _ = 𝔼 w:W,𝔼 a:E,𝔼 d:E,𝔼 t:ZMod p,B t (endpointLayout e (w,(a,d))) := by
        simp_rw [pair]
      _ = 𝔼 w:W,𝔼 t:ZMod p,𝔼 a:E,𝔼 d:E,B t (endpointLayout e (w,(a,d))) :=
        expect_congr rfl (fun w _=>(swap_two_heights (fun t a d=>B t (endpointLayout e (w,(a,d))))).symm)
      _ = _ := full_endpoint_fubini e B
  have squared (w:W) (t:ZMod p) :
      Complex.normSq (𝔼 a:E,A (H w) (t+q*embed a))=(𝔼 a:E,𝔼 d:E,val w t a d).re :=
    true_window_square_expansion f χ (physicalFrequency c) (H w) t q
  have mass : (𝔼 w:W,𝔼 t:ZMod p,Complex.normSq (𝔼 a:E,A (H w) (t+q*embed a)))=
      (𝔼 t:ZMod p,endpointBoxAverage (F t)).re := by
    rw [←connection]
    simp only [squared,Complex.re_expect]
  refine ⟨P,degree,?_⟩
  apply (signal.trans (localize_all_fourier_squares n L side b q A)).trans_eq
  exact congrArg ((4:ℝ)^n*·) mass

end E138Regularity.Higher
