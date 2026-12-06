import RamseyRowGramBudget
import RamseyRowGramMoments
import RamseyRowCollisionNative
import Mathlib.Tactic.FieldSimp

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Relate counted neighborhood agreements to the signed Gram matrix. -/
theorem twice_agreement_card (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    2*((agreement G u v).card:ℤ)=(Fintype.card V:ℤ)+openGram G u v := by
  classical
  have pred : Finset.univ.filter (fun x => G.Adj v x ↔ G.Adj u x)=agreement G u v := by
    ext x
    simp [agreement]
  have cell (x : V) : 2*(if G.Adj v x ↔ G.Adj u x then (1:ℤ) else 0)=
      1+fullSign G u x*fullSign G v x := by
    by_cases a : G.Adj u x <;> by_cases b : G.Adj v x <;> simp [fullSign,a,b]
  have eqn : (∑x : V,2*(if G.Adj v x ↔ G.Adj u x then (1:ℤ) else 0))=
      ∑x : V,(1+fullSign G u x*fullSign G v x) :=
    Finset.sum_congr rfl (fun x _=>cell x)
  simpa only [←Finset.mul_sum,Finset.sum_boole,pred,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,openGram] using eqn

private theorem vc_of_whole_collision {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (room : (2^q-1)*(∑u : V,∑v : V,(agreement G u v).card^q)<(Fintype.card V)^(q+2)) :
    q≤(Finset.univ.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  classical
  have full : (Fintype.card (Finset (Fin q))-1)*
      (∑t : Fin q → V,projectedCollisions Finset.univ (traceAt G t))<
      (Finset.univ : Finset (Fin q → V)).card*(Finset.univ:Finset V).card^2 := by
    rw [total_projected_collisions]
    simpa only [Fintype.card_finset,Fintype.card_fin,Finset.card_univ,Fintype.card_fun,pow_add] using room
  obtain ⟨t,_,all⟩:=exists_full_projection (Finset.univ:Finset V)
    (Finset.univ : Finset (Fin q → V)) (traceAt G) full
  have sh : (Finset.univ.image (traceAt G t)).Shatters (Finset.univ : Finset (Fin q)) := by
    intro P _
    exact ⟨P,by rw [all];exact Finset.mem_univ _,Finset.univ_inter _⟩
  simpa only [Finset.card_univ,Fintype.card_fin] using sh.card_le_vcDim.trans (trace_vcDim_le G Finset.univ t)

/-- When the first two full signed Gram moments satisfy their respective
bounds, ordinary open neighborhoods shatter q distinct actual vertices. -/
theorem vc_of_graph_gram_moments (G : SimpleGraph V) [DecidableRel G.Adj]
    (C₁ C₂ q : ℕ) (np : 0<Fintype.card V)
    (mean : (∑u : V,∑v : V,openGram G u v)≤(C₁:ℤ)*(Fintype.card V:ℤ)^2)
    (energy : (∑u : V,∑v : V,(openGram G u v)^2)≤(C₂:ℤ)*(Fintype.card V:ℤ)^3)
    (size : (C₁+C₂+1)*((2:ℕ)^q)^2≤Fintype.card V) :
    q≤(Finset.univ.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  classical
  let n:ℝ:=Fintype.card V
  let x:=fun p : V×V=>(openGram G p.1 p.2:ℝ)/n
  have pos : 0<n:=by dsimp only [n];exact_mod_cast np
  have val (p : V×V) : (2:ℝ)*(agreement G p.1 p.2).card=n+(openGram G p.1 p.2:ℝ) := by
    dsimp only [n]
    exact_mod_cast twice_agreement_card G p.1 p.2
  have lo (p : V×V) : -1≤x p := by
    apply (le_div_iff₀ pos).mpr
    have nonneg : (0:ℝ)≤(agreement G p.1 p.2).card:=by positivity
    linarith only [val p,nonneg]
  have hi (p : V×V) : x p≤1 := by
    apply (div_le_iff₀ pos).mpr
    have cap : ((agreement G p.1 p.2).card:ℝ)≤n:=by
      dsimp only [n]
      exact_mod_cast Finset.card_le_univ (agreement G p.1 p.2)
    linarith only [val p,cap]
  have link (p : V×V) : n*x p=(openGram G p.1 p.2:ℝ) := by
    dsimp only [x]
    rw [mul_comm n,div_mul_cancel₀ _ pos.ne']
  have meanR : (∑u : V,∑v : V,(openGram G u v:ℝ))≤(C₁:ℝ)*n^2 := by
    dsimp only [n]
    exact_mod_cast mean
  have energyR : (∑u : V,∑v : V,(openGram G u v:ℝ)^2)≤(C₂:ℝ)*n^3 := by
    dsimp only [n]
    exact_mod_cast energy
  have mx : (∑i,x i)≤(C₁:ℝ)*(Fintype.card V) := by
    change (∑i,x i)≤(C₁:ℝ)*n
    simp only [x,Fintype.sum_prod_type,←Finset.sum_div]
    exact (div_le_iff₀ pos).mpr (by nlinarith only [meanR])
  have ex : (∑i,(x i)^2)≤(C₂:ℝ)*(Fintype.card V) := by
    change (∑i,(x i)^2)≤(C₂:ℝ)*n
    simp only [x,div_pow,Fintype.sum_prod_type,←Finset.sum_div]
    exact (div_le_iff₀ (pow_pos pos 2)).mpr (by nlinarith only [energyR])
  have normalized:=normalized_gram_room x (Fintype.card V) C₁ C₂ q np
    (by rw [Fintype.card_prod,pow_two]) lo hi mx ex size
  let A:=fun (u v : V)=>((agreement G u v).card:ℝ)
  have term (u v : V) : (2:ℝ)^q*(A u v)^q=n^q*(1+x (u,v))^q := by
    rw [←mul_pow,←mul_pow]
    apply congrArg (fun y : ℝ=>y^q)
    dsimp only [A]
    nlinarith only [val (u,v),link (u,v)]
  have matchSum : (2:ℝ)^q*(∑u : V,∑v : V,(A u v)^q)=n^q*(∑i : V×V,(1+x i)^q) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun u _=>Finset.sum_congr rfl (fun v _=>term u v))
  have weighted:=congrArg (fun y : ℝ=>((2:ℝ)^q-1)*y) matchSum
  change ((2:ℝ)^q-1)*(∑i : V×V,(1+x i)^q)<(2:ℝ)^q*n^2 at normalized
  have strict:=mul_lt_mul_of_pos_left normalized (pow_pos pos q)
  have actual : ((2:ℝ)^q-1)*(∑u : V,∑v : V,(A u v)^q)<n^(q+2) := by
    rw [pow_add]
    by_contra! wrong
    have scaled:=mul_le_mul_of_nonneg_left wrong (show 0≤(2:ℝ)^q by positivity)
    nlinarith only [scaled,strict,weighted]
  apply vc_of_whole_collision
  apply (Nat.cast_lt (α:=ℝ)).mp
  have mp : 1≤(2:ℕ)^q:=Nat.pow_pos (by decide)
  push_cast [Nat.cast_sub mp]
  exact actual

/-- Full finite Ramsey consequence at variable conference slack. -/
theorem slack_gram_vc_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B s q : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (gap : (s:ℤ)=4*(B:ℤ)+1-Fintype.card V)
    (size : 36*(s+1)*((2:ℕ)^q)^2≤Fintype.card V) :
    q≤(Finset.univ.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  have one : 1≤((2:ℕ)^q)^2:=Nat.pow_pos (Nat.pow_pos (by decide))
  have low:=Nat.mul_le_mul_left (36*(s+1)) one
  obtain ⟨m,e⟩:=avoider_gram_moments G hk bp cap red blue (by omega) (by omega) gap
  apply vc_of_graph_gram_moments G (2*(s+1)) (32*(s+1)) q (by omega)
  · simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using m
  · simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using e
  · exact (Nat.mul_le_mul_right _ (show 2*(s+1)+32*(s+1)+1≤36*(s+1) by omega)).trans size

/-- One vertex below conference order, all ordinary neighborhood rows have
VC dimension at least q once 16·4^q≤N, with no logarithmic factor. -/
theorem one_below_gram_vc_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B q : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B)
    (size : 16*((2:ℕ)^q)^2≤Fintype.card V) :
    q≤(Finset.univ.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  obtain ⟨m,e⟩:=one_below_gram_moments G hk bp cap red blue order
  apply vc_of_graph_gram_moments G 2 12 q (by omega) m e
  exact (Nat.mul_le_mul_right _ (by decide : 2+12+1≤16)).trans size

end Erdos77RowBalls

#print axioms Erdos77RowBalls.twice_agreement_card
#print axioms Erdos77RowBalls.vc_of_graph_gram_moments
#print axioms Erdos77RowBalls.slack_gram_vc_lower
#print axioms Erdos77RowBalls.one_below_gram_vc_lower
