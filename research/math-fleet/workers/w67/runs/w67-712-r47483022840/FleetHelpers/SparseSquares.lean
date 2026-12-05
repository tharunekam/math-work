import FleetHelpers.SquareSampling
import FleetHelpers.MultipartiteLimit

noncomputable section
namespace FleetHelpers.SparseSquares
open Finset Filter
open scoped Topology
open FleetHelpers.FiniteMultipartite (Face)

/-- On a sequence of complete multipartite orientations it suffices that the
fraction of four-sets inducing an alternating directed square tends to zero.
The partitions, orientations and ordinary edge subfamilies may vary with n. -/
theorem limiting (H : (n : ℕ)→Finset (Finset (Fin n)))
    (c : (n : ℕ)→Fin n→Fin n) (r : (n : ℕ)→Fin n→Fin n→Prop) (d : ℝ)
    (represented : ∀ᶠ n in atTop,(∀ e∈H n,e.card=3) ∧
      (∀ {i j},r n i j→¬r n j i) ∧ (∀ {i j},c n i=c n j→¬r n i j) ∧
      (∀ {i j},c n i≠c n j→r n i j ∨ r n j i) ∧
      ∀ i j k,({i,j,k}:Finset (Fin n))∈H n→Face (c n) (r n) i j k)
    (edges : Tendsto (fun n=>((H n).card:ℝ)/n.choose 3) atTop (𝓝 d))
    (squares : Tendsto (fun n=>((SquareSampling.violations (c n) (r n)).card:ℝ)/n.choose 4)
      atTop (𝓝 0)) : d≤5/9 := by
  have fixed (m : ℕ) (hm : 4≤m) :
      d≤((5*m^3/54:ℕ):ℝ)/m.choose 3 := by
    let u : ℝ := ((5*m^3/54:ℕ):ℝ)/m.choose 3
    have lim : Tendsto (fun n=>u+(m.choose 4:ℝ)*(((SquareSampling.violations (c n) (r n)).card:ℝ)/n.choose 4))
        atTop (𝓝 u) := by
      simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x:=u)).add
        ((tendsto_const_nhds (x:=(m.choose 4:ℝ))).mul squares)
    apply le_of_tendsto_of_tendsto edges lim
    filter_upwards [represented,eventually_ge_atTop m] with n h hn
    obtain ⟨hu,asym,within,across,sub⟩ := h
    have bound := SquareSampling.density (H n) hu (c n) (r n) asym within across sub m hm
      (by simpa only [Fintype.card_fin] using hn)
    simpa only [u,Fintype.card_fin,mul_div_assoc] using bound
  have upper : ∀ᶠ m : ℕ in atTop,d≤5/9+5/(m:ℝ) := by
    filter_upwards [eventually_ge_atTop 4] with m hm
    have cap : 54*(5*m^3/54)≤5*m^3 := by omega
    exact (fixed m hm).trans (MultipartiteLimit.rate m _ hm cap)
  have lim : Tendsto (fun m : ℕ=>(5/9:ℝ)+5/(m:ℝ)) atTop (𝓝 (5/9)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(5/9:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (5:ℝ))
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=d)) lim upper

#print axioms limiting
end FleetHelpers.SparseSquares
