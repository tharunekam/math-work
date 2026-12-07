import InvariantLeafCoordinates
import TubeInterpolation

open scoped BigOperators
namespace VegaInvariantSubdivision.Leaf
open VegaInvariantSubdivision VegaInvariantSubdivision.Real VegaInvariantInterpolation
open VegaC00Primitive VegaInvariantPolicies W113Vega13

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem original_symmetric : Symmetric FlatVega.graph := by
  change ∀ i j : Fin 13, FlatVega.graph i j → FlatVega.graph j i
  decide +kernel

/-- A literal policy leaf yields a feasible original selector with the full
one-unit margin in the registered triangular table of mixed energies. -/
theorem policy_original (c : Cell) (m k : Nat) (wf : WellFormed c)
    (valid : verify c (.policy m k)=true) (w : Fin 4 → ℝ) (inside : Contains c w) :
    ∃ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s ∧
      W113Vega13.AffineSelectors.energy Adj s / 2 ≤
        3/160 - 1/(160*(c.den:ℝ)*(c.den:ℝ)) := by
  obtain ⟨p,positive,one,model⟩ := contains_mixture wf inside
  obtain ⟨validFit,tests⟩ := split_both valid
  obtain ⟨coord,fittings⟩ := split_both validFit
  let raw (i : Fin 4) := selector (corner c i) c.den m k
  let x (i : Fin 4) := normalized (raw i) (2*c.den)
  have pieces (i : Fin 4) :
      (∑ v : V, x i v)=1/2 ∧ ∀ v : V, 0≤x i v ∧ x i v≤cornerCap c i v := by
    exact normalized_fit wf.1 coord (every_value fittings i.val i.isLt)
  have dp : 0<(c.den:ℝ) := by exact_mod_cast wf.1
  let K : ℝ := 3/160-1/(160*(c.den:ℝ)*(c.den:ℝ))
  have ordered (i j : Fin 4) (ij : j.val ≤ i.val) :
      VegaTransport.form FlatVega.graph (x i) (x j)/2 ≤ K := by
    have ht := every_value (every_value tests i.val i.isLt) j.val (by omega)
    have natBound := Nat.le_of_ble_eq_true ht
    have realBound : 20*(bilinear (raw i) (raw j):ℝ)+1≤3*(c.den:ℝ)*(c.den:ℝ) := by
      exact_mod_cast natBound
    have value := policy_scale dp realBound
    calc
      _ = (bilinear (raw i) (raw j):ℝ)/(8*(c.den:ℝ)*(c.den:ℝ)) := by
        change VegaTransport.form FlatVega.graph (normalized (raw i) (2*c.den))
          (normalized (raw j) (2*c.den))/2=_
        rw [normalized_form]
        push_cast
        field_simp [dp.ne'] <;> ring
      _ ≤ _ := value
  have cross (i j : Fin 4) : VegaTransport.form FlatVega.graph (x i) (x j)/2 ≤ K := by
    rcases le_total j.val i.val with ij | ji
    · exact ordered i j ij
    · rw [VegaTube.symmetric_form FlatVega.graph original_symmetric (x i) (x j)]
      exact ordered j i ji
  obtain ⟨fit,hm,energy⟩ := policy_leaf FlatVega.graph p positive one (cornerCap c) x
    (fun i => (pieces i).2) (fun i => (pieces i).1) K cross
  rw [model] at fit
  exact ⟨onOriginal (mix p x),original_of_flat (cap w) (mix p x) K fit hm energy⟩

/-- A literal transfer leaf gives a feasible original selector by transporting
the fitted selector at the integer sum of its four corner capacities. -/
theorem transfer_original (c : Cell) (m k : Nat) (wf : WellFormed c)
    (valid : verify c (.transfer m k)=true) (w : Fin 4 → ℝ) (inside : Contains c w) :
    ∃ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s ∧
      W113Vega13.AffineSelectors.energy Adj s / 2 ≤
        3/160 - 1/(320*(8*(c.den:ℝ))*(8*(c.den:ℝ))) := by
  obtain ⟨p,positive,one,model⟩ := contains_mixture wf inside
  obtain ⟨coord,rest⟩ := split_both valid
  obtain ⟨fitted,tests⟩ := split_both rest
  let W := centerMass c
  let d := 4*c.den
  let z := 2*d
  let raw := selector W d m k
  let e := bilinear raw raw
  let ctr := normalized (weight W) d
  let s := normalized raw z
  have dp : 0<c.den := wf.1
  have dpos : 0<d := Nat.mul_pos (by decide : 0<4) dp
  have zp : 0<z := Nat.mul_pos (by decide : 0<2) dpos
  have zR : 0<(z:ℝ) := by exact_mod_cast zp
  have dR : 0<(c.den:ℝ) := by exact_mod_cast dp
  have scale : (z:ℝ)=8*(c.den:ℝ) := by dsimp [z,d]; push_cast; ring
  have fit : (∑ v : V,s v)=1/2 ∧ ∀ v : V, 0 ≤ s v ∧ s v ≤ ctr v :=
    normalized_fit dpos coord fitted
  have centerOne : (∑ v : V,ctr v)=1 := cap_mass W d dpos (center_mass c wf)
  have cornerOne (i : Fin 4) : (∑ v : V,cornerCap c i v)=1 :=
    cap_mass (corner c i) c.den wf.1 (wf.2 i.val)
  have cornerPos (i : Fin 4) (v : V) : 0≤cornerCap c i v :=
    div_nonneg (Nat.cast_nonneg _) dR.le
  let E : ℝ := (e:ℝ)/(2*(z:ℝ)*(z:ℝ))
  let K : ℝ := 3/160-1/(320*(z:ℝ)*(z:ℝ))
  let R : ℝ := 4*(K-E)
  have anchorCost : VegaTransport.form FlatVega.graph s s/2 = E := by
    change VegaTransport.form FlatVega.graph (normalized raw z) (normalized raw z)/2=_
    rw [normalized_form]
    dsimp [E,e]
    field_simp [zR.ne'] <;> ring
  have radii (i : Fin 4) : (∑ v : V,|ctr v-cornerCap c i v|)≤R := by
    let L := l1 (corner c i) W 4
    have nle := Nat.le_of_ble_eq_true (every_value tests i.val i.isLt)
    have rle : 160*((e:ℝ)+(L:ℝ)*(z:ℝ))+1≤6*(z:ℝ)*(z:ℝ) := by exact_mod_cast nle
    have budget := transfer_scale zR rle
    have dist : (∑ v : V,|ctr v-cornerCap c i v|) = 2*(L:ℝ)/(z:ℝ) := by
      change (∑ v : V, |normalized (weight W) (4*c.den) v -
          normalized (weight (corner c i)) c.den v|)=_
      rw [normalized_distance (corner c i) W c.den dp,scale]
      dsimp [L]
      field_simp [dR.ne'] <;> ring
    rw [dist]
    change (e:ℝ)/(2*(z:ℝ)*(z:ℝ))+(2*(L:ℝ)/(z:ℝ))/4≤K at budget
    change 2*(L:ℝ)/(z:ℝ) ≤ 4*(K-(e:ℝ)/(2*(z:ℝ)*(z:ℝ)))
    linarith only [budget]
  have allowance : VegaTransport.form FlatVega.graph s s/2 + R/4 ≤ K := by
    rw [anchorCost]
    dsimp [R]
    linarith
  obtain ⟨t,box,half,bound⟩ := transfer_leaf FlatVega.graph p positive one (cornerCap c)
    cornerPos cornerOne ctr s centerOne fit.2 fit.1 R K radii allowance
  rw [model] at box
  obtain ⟨physical,cost⟩ := original_of_flat (cap w) t K box half bound
  refine ⟨onOriginal t,physical,?_⟩
  change W113Vega13.AffineSelectors.energy Adj (onOriginal t)/2 ≤
    3/160-1/(320*(z:ℝ)*(z:ℝ)) at cost
  simpa only [scale] using cost

end
end VegaInvariantSubdivision.Leaf
#print axioms VegaInvariantSubdivision.Leaf.policy_original
#print axioms VegaInvariantSubdivision.Leaf.transfer_original
