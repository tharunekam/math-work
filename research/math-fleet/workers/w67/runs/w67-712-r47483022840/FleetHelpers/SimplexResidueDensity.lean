import FleetHelpers.SimplexResidueAverage
import FleetHelpers.OddSimplexDensity

namespace FleetHelpers.SimplexResidueDensity
open Finset FleetHelpers.OddSimplexFaces FleetHelpers.Erdos712

theorem cancel (I V r m B c p e S : ℝ) (hI : 0<I) (hV : 0<V) (hB : 0≤B) (hm : 1≤m)
    (edge : r*e=I*m*p) (face : e*(m-1)=V*(r+1)*p) (volume : I*m*(m-1)=V*r*(r+1))
    (opp : I*(e*(m-1)+S)≤(r*e)*(I*m-r*e))
    (charge : V*(c*r)+B*c*(e*(m-1))≤B*(c*(V*r)+S)) :
    m*(B*(r*(r+1)*p^2-(r+1)*(r-1-c)*p-c*r)+c*r)≤
      B*(c+1)*(r+1)*p-B*c*r+c*r := by
  let s := S/V
  have sh : S=V*s := by dsimp [s]; field_simp [hV.ne']
  have scaled : (I*V)*((m-1)*((r+1)*p+s)) ≤ (I*V)*(r*(r+1)*m*p*(1-p)) := calc
    _ = (m-1)*(I*(e*(m-1)+S)) := by rw [face,sh]; ring
    _ ≤ (m-1)*((r*e)*(I*m-r*e)) := mul_le_mul_of_nonneg_left opp (sub_nonneg.mpr hm)
    _ = _ := by
      rw [edge]
      linear_combination I*m*p*(1-p)*volume
  have o : (m-1)*((r+1)*p+s) ≤ r*(r+1)*m*p*(1-p) := by
    by_contra! bad
    exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_left bad (mul_pos hI hV))
  have scaled2 : V*(c*r+B*c*(r+1)*p) ≤ V*(B*(c*r+s)) := calc
    _ = V*(c*r)+B*c*(e*(m-1)) := by rw [face]; ring
    _ ≤ _ := charge
    _ = _ := by rw [sh]; ring
  have a : c*r+B*c*(r+1)*p ≤ B*(c*r+s) := by
    by_contra! bad
    exact (not_lt_of_ge scaled2) (mul_lt_mul_of_pos_left bad hV)
  nlinarith only [mul_le_mul_of_nonneg_left o hB,
    mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hm)]

/-- The density of the registered finite extremum obeys the residue polynomial with explicit
order-dependent error. The host has r+t vertices and B simplex faces. -/
theorem finite {n a t c : ℕ} (ht : 0<t) (hn : a+1+t≤n)
    (hc : c≤((a+1)*(a+1+t).choose (a+2))%t) :
    let r : ℝ := (a+1 : ℕ)
    let B : ℝ := (a+1+t).choose (a+2)
    let p := edgeDensity n (a+2) (a+1)
    ((n-a:ℕ):ℝ)*(B*(r*(r+1)*p^2-(r+1)*(r-1-(c:ℝ))*p-(c:ℝ)*r)+(c:ℝ)*r) ≤
      B*((c:ℝ)+1)*(r+1)*p-B*(c:ℝ)*r+(c:ℝ)*r := by
  classical
  obtain ⟨F,hu,hf,he⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n (show a+1≤a+2 by omega)
  let r : ℝ := (a+1 : ℕ)
  let I : ℝ := n.choose a
  let C : ℝ := n.choose (a+1)
  let V : ℝ := n.choose (a+2)
  let m : ℝ := (n-a:ℕ)
  let e : ℝ := F.card
  let B : ℝ := (a+1+t).choose (a+2)
  let p := edgeDensity n (a+2) (a+1)
  let σ : ℕ := ∑ Q∈(univ : Finset (Fin n)).powersetCard (a+2),
    (edgesOn F (a+1) Q).card*((a+1)-(edgesOn F (a+1) Q).card)
  have hi : 0<I := by exact_mod_cast Nat.choose_pos (by omega : a≤n)
  have hv : 0<V := by exact_mod_cast Nat.choose_pos (by omega : a+2≤n)
  have hC : 0<C := by exact_mod_cast Nat.choose_pos (by omega : a+1≤n)
  have hm : 1≤m := by exact_mod_cast (show 1≤n-a by omega)
  have gap : ((n-(a+1):ℕ):ℝ)=m-1 := by
    have x : ((n-(a+1):ℕ):ℝ)+1=m := by exact_mod_cast (show n-(a+1)+1=n-a by omega)
    linarith
  have ep : e=C*p := by
    dsimp [e,C,p,edgeDensity]
    rw [he]
    field_simp [hC.ne']
  have first : r*C=I*m := by
    dsimp [r,C,I,m]
    rw [mul_comm]
    exact_mod_cast FleetHelpers.OddSimplexDensity.choose_step n a
  have sec : V*(r+1)=C*(m-1) := by
    rw [← gap]
    dsimp [V,C,r]
    exact_mod_cast FleetHelpers.OddSimplexDensity.choose_step n (a+1)
  have edge : r*e=I*m*p := by rw [ep,← first]; ring
  have face : e*(m-1)=V*(r+1)*p := by rw [ep,sec]; ring
  have vol : I*m*(m-1)=V*r*(r+1) := by
    rw [← first]
    linear_combination -r*sec
  have cap : F.card≤n.choose (a+1) := by
    have s : F⊆(univ : Finset (Fin n)).powersetCard (a+1) :=
      fun x hx => mem_powersetCard.mpr ⟨subset_univ _,hu x hx⟩
    simpa using card_le_card s
  have bounded : (a+1)*F.card≤n.choose a*(n-a) := calc
    _ ≤ (a+1)*n.choose (a+1) := Nat.mul_le_mul_left _ cap
    _ = _ := by rw [mul_comm,FleetHelpers.OddSimplexDensity.choose_step]
  have oo := FleetHelpers.SimplexBoundaryMoment.opposite_bound F a hu
  rw [FleetHelpers.SimplexBoundaryMoment.split_loss F (a+1) hu hf] at oo
  have opp : I*(e*(m-1)+(σ:ℝ))≤(r*e)*(I*m-r*e) := by
    rw [← gap]
    have sub : I*m-r*e=((n.choose a*(n-a)-(a+1)*F.card:ℕ):ℝ) := by
      dsimp [I,m,r,e]
      rw [Nat.cast_sub bounded,Nat.cast_mul,Nat.cast_mul]
    rw [sub]
    dsimp [I,e,r]
    exact_mod_cast oo
  have aa := FleetHelpers.SimplexResidueAverage.aggregate F hn ht hf hc
  have ss := FleetHelpers.SimplexResidueAverage.split (c:=c) F hu hf
  have add := Nat.add_le_add_right aa ((a+1+t).choose (a+2)*(c*(F.card*(n-(a+1)))))
  rw [← Nat.mul_add,ss] at add
  have bound : V*((c:ℝ)*r)+B*(c:ℝ)*(e*(m-1))≤B*((c:ℝ)*(V*r)+(σ:ℝ)) := by
    rw [← gap,mul_assoc B]
    dsimp [V,r,B,e]
    exact_mod_cast add
  exact cancel I V r m B c p e σ hi hv (by dsimp [B]; positivity) hm edge face vol opp bound

end FleetHelpers.SimplexResidueDensity
