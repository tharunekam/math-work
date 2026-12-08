import CompletePlanarOriginalPairStage
import OriginalPlanarBoundaryMass
import ChooseActualLiftedPlanarRectangle

open Finset E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- A single genuine physical rectangle of comparable side lengths
retains δ/48 of its ambient sites. Each of these sites comes from the
original marked parent and its full original vector is reconstructed by
one bounded alternative. The two ordinary integer strides are the same. -/
theorem positive_original_planar_biaffine_rectangle {P p W H : ℕ} [Fact P.Prime] [Fact p.Prime]
    [Nonempty (Fin H)] {G I : Type} [AddCommGroup G]
    (A : Set (G × Fin H)) (F : G → Fin H → I → ZMod p) (a q : G)
    (S : Finset (Fin W × Fin H)) (inside : ∀ w ∈ S, (a+w.1.val • q,w.2) ∈ A)
    (horizontal : ∀ y, IsAddFreimanHom 6 {z : G | (z,y) ∈ A} Set.univ (fun z => F z y))
    (rows : ∀ k : Fin W, ∃ c m : I → ZMod p, ∀ y, (k,y) ∈ S → ∀ z,
      F (a+k.val • q) y z=c z+(y.val:ZMod p)*m z)
    (h T u : ℕ) (up : 0<u) (height : H≤p) (fits : W≤P) (wrap : 6*(W-1)<P)
    (budget : H*H*u≤h*(h-1)*T) {η δ : ℝ} (ep : 0<η) (dp : 0<δ)
    (pairMass : η*(P:ℝ)*H≤(u:ℝ)) (mass : δ*((W*H:ℕ):ℝ)≤S.card) (host : P≤24*W)
    (loss : ((W*(h-1)+T:ℕ):ℝ)≤δ*((W*H:ℕ):ℝ)/4)
    (r : ℕ) (rp : 1≤r) (power : 1≤η*(4:ℝ)^r) :
    ∃ J : ℕ, J*u≤S.card ∧
      let U := uniformFreimanRank η r
      let R := max 1 ((J:ℝ)*(U:ℝ))
      let ρ := min 1 (η/(8*max 1 (U:ℝ)))
      ∀ C : ℕ, 0<C → (4*C)^2≤P → 192≤δ*C → P≤C*H → 64*R*Real.log (64/ρ)≤Real.log (P:ℝ) →
      ∃ (d K w h₁ x₀ y₀ : ℕ) (marks : Finset (Fin w × Fin h₁)), 0<J ∧ 0<d ∧ 0<K ∧
        Real.exp (Real.log (P:ℝ)/(64*R))≤2*(K:ℝ) ∧ C*(d*w)≤P ∧
        K≤w ∧ w<2*K ∧ K≤h₁ ∧ h₁<2*K ∧ marks.Nonempty ∧ (δ/48)*((w*h₁:ℕ):ℝ)≤marks.card ∧
        (∀ j : Fin w, x₀+j.val*d<W) ∧ (∀ k : Fin h₁, y₀+k.val*d<H) ∧
        ∃ c₀ c₁ c₂ c₃ : Fin J → I → ZMod p, ∀ z ∈ marks, ∃ s ∈ S,
          s.1.val=x₀+z.1.val*d ∧ s.2.val=y₀+z.2.val*d ∧ ∃ i, ∀ t,
          F (a+s.1.val • q) s.2 t=c₀ i t+(z.1.val:ZMod p)*c₁ i t+(s.2.val:ZMod p)*c₂ i t+
            ((z.1.val:ZMod p)*(s.2.val:ZMod p))*c₃ i t := by
  classical
  obtain ⟨J,E,_,small,count,stage⟩ := complete_planar_original_pair_stage A F a q S inside
    horizontal rows h T u up height fits wrap budget ep pairMass r rp power
  refine ⟨J,count,?_⟩
  intro U R ρ C cp cap cost vfit space
  obtain ⟨d,K,len,step,_,kp,wide,shape,bij,model⟩ := stage C cp cap space
  have exceptions : (E.card:ℝ)≤δ*((W*H:ℕ):ℝ)/4 :=
    (by exact_mod_cast small.le : (E.card:ℝ)≤((W*(h-1)+T:ℕ):ℝ)).trans loss
  obtain ⟨S',sub,interior,_,enough⟩ := original_planar_boundary_mass dp cp host cost S E mass exceptions
  obtain ⟨z₀,_⟩ := bij.surjective 0
  have vertical : d*K≤H := Nat.le_of_mul_le_mul_left
    (((Nat.mul_le_mul_left C (Nat.mul_le_mul_left d (shape z₀.1).1)).trans
      (shape z₀.1).2.1).trans vfit) cp
  have drift (b) (j : Fin (len b)) : j.val*d≤P/C := by
    apply (Nat.le_div_iff_mul_le cp).mpr
    have h₀ := (Nat.mul_le_mul_left C (Nat.mul_le_mul_left d j.isLt.le)).trans (shape b).2.1
    simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h₀
  obtain ⟨b,h₁,x₀,y₀,marks,wlo,whi,hlo,hhi,ne,dense,position,ys,original⟩ :=
    choose_actual_lifted_planar_rectangle step kp fits vertical len (fun b => (shape b).1)
      (fun b => (shape b).2.2) drift bij S' interior (by positivity : 0<δ/48) enough
  obtain ⟨c₀,c₁,c₂,c₃,atCell⟩ := model b
  have atMark (z) (hz : z ∈ marks) :
      ∃ s ∈ S, s.1.val=x₀+z.1.val*d ∧ s.2.val=y₀+z.2.val*d ∧ ∃ i, ∀ t,
        F (a+s.1.val • q) s.2 t=c₀ i t+(z.1.val:ZMod p)*c₁ i t+(s.2.val:ZMod p)*c₂ i t+
          ((z.1.val:ZMod p)*(s.2.val:ZMod p))*c₃ i t := by
    obtain ⟨s,hs,atX,atY⟩ := original z hz
    obtain ⟨good,kept⟩ := mem_sdiff.mp (sub hs)
    exact ⟨s,good,atX,atY,atCell z.1 s.1 s.2 ((position z.1).2.trans atX.symm) good kept⟩
  obtain ⟨z,hz⟩ := ne
  obtain ⟨_,_,_,_,i,_⟩ := atMark z hz
  have jp : 0<J := Nat.zero_lt_of_lt i.isLt
  exact ⟨d,K,len b,h₁,x₀,y₀,marks,jp,step,kp,wide,(shape b).2.1,wlo,whi,hlo,hhi,
    ne,dense,fun j => (position j).1,ys,c₀,c₁,c₂,c₃,atMark⟩

end E138Regularity.PhysicalProbeSampling
