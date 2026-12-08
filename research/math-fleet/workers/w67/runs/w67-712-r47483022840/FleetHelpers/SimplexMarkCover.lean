import FleetHelpers.SimplexResidueLimit
import FleetHelpers.DeCaenBound

namespace FleetHelpers.SimplexMarkCover
open Finset FleetHelpers.OddSimplexFaces

def clean {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard (r+1)).filter fun Q => (edgesOn F r Q).card=r

theorem clean_uniform {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) :
    (clean F r).IsUniform (r+1) := by
  intro Q hQ
  exact (mem_powersetCard.mp (mem_filter.mp hQ).1).2

/-- The upper-level family of fully saturated simplex faces itself omits a larger clique. -/
theorem clean_free {n r t c : ℕ} (F : Finset (Finset (Fin n))) (hr : 0<r)
    (ht : 0<t) (hc : 0<c) (res : c≤(r*((r+t).choose (r+1)))%t)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) :
    ¬(clean F r).ContainsCompleteHypergraph (r+1) (r+t) := by
  classical
  rintro ⟨X,hX,complete⟩
  have each (Q : Finset (Fin n)) (hQ : Q∈X.powersetCard (r+1)) :
      c*(r-(edgesOn F r Q).card)+(edgesOn F r Q).card*(r-(edgesOn F r Q).card)=0 := by
    have h := (mem_filter.mp (complete hQ)).2
    change (edgesOn F r Q).card=r at h
    simp [h]
  have b := FleetHelpers.SimplexResidueHost.local_bound F r t c X hX ht safe res
  rw [sum_congr rfl each] at b
  have zero : c*r≤0 := by simpa using b
  exact (not_lt_of_ge zero) (Nat.mul_pos hc hr)

theorem clean_density {n r t c : ℕ} (F : Finset (Finset (Fin n))) (hr : 0<r)
    (ht : 0<t) (hc : 0<c) (res : c≤(r*((r+t).choose (r+1)))%t) (hn : r+t≤n)
    (safe : ¬F.ContainsCompleteHypergraph r (r+1)) :
    ((n+1-(r+t):ℕ):ℝ) ≤ (((r+t)-1).choose r:ℝ)*((n-r:ℕ):ℝ)*
      (1-((clean F r).card:ℝ)/(n.choose (r+1):ℝ)) := by
  exact FleetHelpers.DeCaenBound.family_bound (by omega) hn (clean F r) (clean_uniform F r)
    (clean_free F hr ht hc res safe)

theorem rank_eight {n : ℕ} (hn : 11≤n) (F : Finset (Finset (Fin n)))
    (safe : ¬F.ContainsCompleteHypergraph 8 9) :
    ((n+1-11:ℕ):ℝ) ≤ 45*((n-8:ℕ):ℝ)*(1-((clean F 8).card:ℝ)/(n.choose 9:ℝ)) := by
  have b := clean_density (r:=8) (t:=3) (c:=2) F (by decide) (by decide) (by decide)
    (by decide) hn safe
  simpa only [show (8+3-1).choose 8=45 by decide,Nat.cast_ofNat] using b
end FleetHelpers.SimplexMarkCover
