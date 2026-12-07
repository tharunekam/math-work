import InvariantLeafNormalization
import InvariantSubdivisionGeometry
import InvariantTwoPolicies

open scoped BigOperators
namespace VegaInvariantSubdivision.Leaf
open VegaInvariantSubdivision VegaInvariantSubdivision.Real VegaInvariantInterpolation
open VegaInvariantPolicies W113Vega13

noncomputable section

def cap (w : Fin 4 → ℝ) : V → ℝ := capacity (w 0) (w 1) (w 2) (w 3)
def corner (c : Cell) (j : Fin 4) : Mass := atIndex c.vertices j.val
def cornerCap (c : Cell) (j : Fin 4) : V → ℝ := normalized (weight (corner c j)) c.den

def classOf (i : V) : Fin 4 :=
  match i.val with
  | 0 | 3 | 11 | 12 => 0
  | 1 | 2 | 7 | 10 => 1
  | 4 => 2
  | _ => 3

private theorem original_entry (v : Mass) (i : V) :
    (weight v i.val : ℝ) = entry v (classOf i) := by fin_cases i <;> rfl

private theorem cap_coordinate (w : Fin 4 → ℝ) (i : V) : cap w i = w (classOf i) := by
  fin_cases i <;> rfl

private theorem four_sum {T : Type*} [AddCommMonoid T] (f : Fin 4 → T) :
    (∑ i,f i) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;> rfl

private theorem thirteen_sum {T : Type*} [AddCommMonoid T] (f : V → T) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;> rfl

theorem contains_mixture {c : Cell} {w : Fin 4 → ℝ} (wf : WellFormed c) (inside : Contains c w) :
    ∃ p : Fin 4 → ℝ, (∀ j, 0≤p j) ∧ (∑ j,p j)=1 ∧ mix p (cornerCap c)=cap w := by
  obtain ⟨a,b,e,f,ha,hb,he,hf,hs,coords⟩ := inside
  let p : Fin 4 → ℝ := Fin.cases a (Fin.cases b (Fin.cases e (fun _ => f)))
  have dp : 0<(c.den:ℝ) := by exact_mod_cast wf.1
  refine ⟨p, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> first | exact ha | exact hb | exact he | exact hf
  · rw [four_sum]; exact hs
  · funext i
    rw [cap_coordinate]
    unfold mix
    rw [four_sum]
    change a*((weight c.vertices.a i.val : ℝ)/c.den) +
      b*((weight c.vertices.b i.val : ℝ)/c.den) + e*((weight c.vertices.c i.val : ℝ)/c.den) +
      f*((weight c.vertices.d i.val : ℝ)/c.den) = w (classOf i)
    simp only [original_entry]
    have equation := coords (classOf i)
    field_simp [dp.ne'] <;> nlinarith only [equation]

theorem cap_mass (v : Mass) (d : Nat) (dp : 0<d) (exactMass : orbitMass v=d) :
    (∑ i : V, normalized (weight v) d i) = 1 := by
  have sm : (∑ i : V, weight v i.val)=d := by
    rw [thirteen_sum,←exactMass]
    change v.a+v.b+v.b+v.a+v.c+v.d+v.d+v.b+v.d+v.d+v.b+v.a+v.a=
      4*v.a+4*v.b+v.c+4*v.d
    omega
  have sr : (∑ i : V, (weight v i.val : ℝ)) = (d:ℝ) := by exact_mod_cast sm
  have dpR : 0<(d:ℝ) := by exact_mod_cast dp
  simp only [normalized,← Finset.sum_div,sr,div_self dpR.ne']

def centerMass (c : Cell) : Mass :=
  tabulate fun t => VegaC00Primitive.tabulateSum 4 (fun i => atIndex (atIndex c.vertices i) t)

theorem center_mass (c : Cell) (wf : WellFormed c) : orbitMass (centerMass c)=4*c.den := by
  have h₀ := wf.2 0
  have h₁ := wf.2 1
  have h₂ := wf.2 2
  have h₃ := wf.2 3
  have four (f : Nat → Nat) :
      VegaC00Primitive.tabulateSum 4 f = f 0 + f 1 + f 2 + f 3 := by
    change (((0 + f 0) + f 1) + f 2) + f 3 = _
    rw [Nat.zero_add]
  simp only [orbitMass, centerMass, tabulate, four, atIndex] at h₀ h₁ h₂ h₃ ⊢
  omega

private theorem one_distance (a b d : Nat) (pd : 0<d) :
    |(b:ℝ)/(4*(d:ℝ)) - (a:ℝ)/(d:ℝ)| =
      (((4*a-b)+(b-4*a) : Nat) : ℝ)/(4*(d:ℝ)) := by
  have dp : 0<(d:ℝ) := by exact_mod_cast pd
  have dz : 0<4*(d:ℝ) := mul_pos (by norm_num) dp
  have eq : (b:ℝ)/(4*(d:ℝ)) - (a:ℝ)/(d:ℝ) = ((b:ℝ)-4*(a:ℝ))/(4*(d:ℝ)) := by
    field_simp [dp.ne'] <;> ring
  rw [eq,abs_div,abs_of_pos dz]
  congr 1
  rcases le_total (4*a) b with h | h
  · have hr : 4*(a:ℝ)≤(b:ℝ) := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr hr)] <;> norm_num
  · have hr : (b:ℝ)≤4*(a:ℝ) := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr hr)] <;> push_cast <;> ring

theorem normalized_distance (w u : Mass) (d : Nat) (pos : 0<d) :
    (∑ i : V, |normalized (weight u) (4*d) i - normalized (weight w) d i|) =
      (l1 w u 4:ℝ)/(4*(d:ℝ)) := by
  let D (i : V) := (4*weight w i.val-weight u i.val)+(weight u i.val-4*weight w i.val)
  have count : (∑ i : V,D i) = l1 w u 4 := by
    rw [thirteen_sum]
    simp [D,weight,l1] <;> omega
  have cr : (∑ i : V,(D i:ℝ)) = (l1 w u 4:ℝ) := by exact_mod_cast count
  calc
    _ = ∑ i : V,(D i:ℝ)/(4*(d:ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [normalized,Nat.cast_mul,Nat.cast_ofNat,D] using
        one_distance (weight w i.val) (weight u i.val) d pos
    _ = _ := by rw [← Finset.sum_div,cr]

/-- Pull an actual feasible flat selector on the literal graph to the original Vertex and Adj. -/
theorem original_of_flat (w x : V → ℝ) (K : ℝ)
    (box : ∀ i, 0≤x i ∧ x i≤w i) (mass : (∑ i,x i)=1/2)
    (cost : VegaTransport.form FlatVega.graph x x/2 ≤ K) :
    Feasible (onOriginal w) (onOriginal x) ∧
      W113Vega13.AffineSelectors.energy Adj (onOriginal x)/2 ≤ K := by
  refine ⟨⟨fun v => box (FlatVega.flatten v),(FlatVega.flatten.sum_comp x).trans mass⟩,?_⟩
  unfold onOriginal
  rw [FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph FlatVega.graph_agrees x]
  exact cost

end
end VegaInvariantSubdivision.Leaf
#print axioms VegaInvariantSubdivision.Leaf.contains_mixture
#print axioms VegaInvariantSubdivision.Leaf.center_mass
#print axioms VegaInvariantSubdivision.Leaf.normalized_distance
#print axioms VegaInvariantSubdivision.Leaf.original_of_flat
