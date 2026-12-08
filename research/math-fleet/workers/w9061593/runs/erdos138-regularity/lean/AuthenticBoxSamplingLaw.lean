import PhysicalFourierEndpointAverage

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

/-- All horizontal side pairs and the two height samples are the same
physical coordinates as two independently sampled full endpoint vectors. -/
def endpointLayout {n:ℕ} {I:Type*} (e:Fin (n+1)≃Option (Fin n)) :
    ((Fin n→I×I)×(I×I))≃((Fin (n+1)→I)×(Fin (n+1)→I)) where
  toFun z:=(fun i=>Option.elim (e i) z.2.1 (fun j=>(z.1 j).1),
    fun i=>Option.elim (e i) z.2.2 (fun j=>(z.1 j).2))
  invFun z:=(fun j=>(z.1 (e.symm (some j)),z.2 (e.symm (some j))),
    (z.1 (e.symm none),z.2 (e.symm none)))
  left_inv:=by rintro ⟨t,a,b⟩;simp
  right_inv:=by
    rintro ⟨l,r⟩
    have recover (F:Fin (n+1)→I) (j:Option (Fin n)) :
        Option.elim j (F (e.symm none)) (fun i=>F (e.symm (some i)))=F (e.symm j) := by
      cases j <;> rfl
    apply Prod.ext
    · funext i
      exact (recover l (e i)).trans (by rw [e.symm_apply_apply])
    · funext i
      exact (recover r (e i)).trans (by rw [e.symm_apply_apply])

private theorem pair_expect_physical {A B:Type*} [Fintype A] [Fintype B] (F:A→B→ℂ) :
    (𝔼 e:A×B,F e.1 e.2)=𝔼 a:A,𝔼 b:B,F a b := by
  simpa only [univ_product_univ] using
    Finset.expect_product univ univ (fun u:A×B=>F u.1 u.2)

/-- The complete joint endpoint law, with the true spatial average,
can be regrouped into the genuine box average at a single translate. -/
theorem full_endpoint_fubini {n:ℕ} {I G:Type*} [Fintype I] [Fintype G]
    (e:Fin (n+1)≃Option (Fin n))
    (B:G→((Fin (n+1)→I)×(Fin (n+1)→I))→ℂ) :
    (𝔼 w:Fin n→I×I,𝔼 t:G,𝔼 a:I,𝔼 b:I,B t (endpointLayout e (w,(a,b)))) =
      𝔼 t:G,𝔼 z:(Fin (n+1)→I)×(Fin (n+1)→I),B t z := by
  rw [Finset.expect_comm (s:=univ) (t:=univ)]
  apply expect_congr rfl
  intro t _
  have reindex : (𝔼 z:(Fin n→I×I)×(I×I),B t (endpointLayout e z))=
      𝔼 z:(Fin (n+1)→I)×(Fin (n+1)→I),B t z :=
    Fintype.expect_equiv (endpointLayout e) _ _ (fun _=>rfl)
  rw [←reindex]
  rw [pair_expect_physical (fun w d=>B t (endpointLayout e (w,d)))]
  apply expect_congr rfl
  intro w _
  exact (pair_expect_physical (fun a b=>B t (endpointLayout e (w,(a,b))))).symm

/-- For every fixed tuple of the genuine endpoints, the common uniform
translation absorbs exactly the horizontal lower endpoints. All phase
and spatial offsets in the reflection family then depend only on t and
the vertex label. -/
theorem square_translate_as_signed_box {p n:ℕ} [Fact p.Prime] (size:n+1<p)
    (c:Finset (Fin n)→ZMod p) (f:ZMod p→ℝ) (χ:AddChar (ZMod p) ℂ) :
    ∃ P : Finset (Option (Fin n))→(ZMod p)[X], (∀ U,(P U).natDegree≤n+1) ∧
    ∀ (q:ZMod p) (b:Fin n→ZMod p) (l r:Option (Fin n)→ZMod p),
      let h (j:Fin n):=b j+q*(r (some j)-l (some j));
      let μ:=∑ S:Finset (Fin n),c S*∏i∈S,h i;
      let e:=finSuccEquiv' (0:Fin (n+1));
      let z (t:ZMod p) (U:Finset (Option (Fin n))) (v:ZMod p):=
        t+(∑i∈U,Option.elim i 0 b)+q*v;
      let R (t:ZMod p) (U:Finset (Option (Fin n))) (v:ZMod p):=
        (f (z t U v):ℂ)*χ ((P U).eval (z t U v));
      (𝔼 t:ZMod p,frequencyIntegrand f μ χ h (t+q*l none)*
          conj (frequencyIntegrand f μ χ h (t+q*r none))) =
        𝔼 t:ZMod p,boxVertexProduct (fun v s=>orientVertex v (R t (physicalMask e v) (∑i,s i)))
          (fun i=>l (e i)) (fun i=>r (e i)) := by
  classical
  obtain ⟨P,degree,orig⟩:=genuine_fourier_signed_box size c f χ
  refine ⟨P,degree,?_⟩
  intro q b l r
  dsimp only
  let h (j:Fin n):=b j+q*(r (some j)-l (some j))
  let μ:=∑ S:Finset (Fin n),c S*∏i∈S,h i
  let D:=q*(∑i,l i)-q*l none
  let F (t:ZMod p):=frequencyIntegrand f μ χ h (t+q*l none)*
    conj (frequencyIntegrand f μ χ h (t+q*r none))
  have shift : (𝔼 t:ZMod p,F t)=𝔼 t:ZMod p,F (t+D) :=
    (Fintype.expect_equiv (Equiv.addRight D) _ _ (fun _=>rfl)).symm
  apply shift.trans
  apply expect_congr rfl
  intro t _
  have one : t+D+q*l none=t+q*(∑i,l i) := by dsimp [D];ring
  have two : t+D+q*r none=t+q*(∑i,l i)+q*(r none-l none) := by dsimp [D];ring
  dsimp only [F]
  rw [one,two]
  exact orig t q b l r

end E138Regularity.Higher
