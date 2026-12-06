module

prelude
public import SmoothOrbitRecurrence
public import DriftGrid

@[expose] public section
namespace Erdos41.SmoothDriftGrid
open Finset DriftGrid SmoothDilationRatios CubicDilationObstruction CubicSlowVariation TwoDilationCounting
open scoped BigOperators

def vertex (v i j : ℕ) := (2^i*3^j)*v
noncomputable def profile (A : Set ℕ) (v i j : ℕ) := density A (vertex v i j)

def DenseCorners (A : Set ℕ) (P v M L : ℕ) :=
  ∀q∈square M,vertex v (q.1*L) (q.2*L)≤P*count A (vertex v (q.1*L) (q.2*L))

private theorem vertex_add (v i j a b : ℕ) :
    vertex v (i+a) (j+b)=(2^a*3^b)*vertex v i j := by
  unfold vertex
  rw [pow_add,pow_add]
  ring

private theorem xmove (v i j : ℕ) : vertex v (i+1) j=2*vertex v i j := by
  unfold vertex
  rw [pow_succ]
  ring

private theorem ymove (v i j : ℕ) : vertex v i (j+1)=3*vertex v i j := by
  unfold vertex
  rw [pow_succ]
  ring

private theorem exp_bound (i b : ℕ) (base : 2≤b) : i<b^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a := Nat.mul_le_mul_left (b^i) base
    rw [pow_succ]
    omega

/-- A uniformly dense collection of tile corners forces quadratic absolute
variation on the 2,3 exponent grid. -/
theorem quadratic_energy (P : ℕ) (pp : 0<P) :
    ∃L t : ℕ,0<L ∧ 0<t ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v M : ℕ,0<v →
      DenseCorners A P v M L →
      (M:ℝ)^2*(1/(t:ℝ))≤∑q∈square (M*L),energy (profile A v) q := by
  obtain ⟨K,t,tp,all⟩ := SmoothOrbitRecurrence.uniform P pp
  let L := K+1
  refine ⟨L,t,by omega,tp,?_⟩
  intro A B3 v M vp dense
  apply tiled_sum M L (1/(t:ℝ)) (energy (profile A v))
  · exact fun q => add_nonneg (abs_nonneg _) (abs_nonneg _)
  · intro q hq
    let i := q.1*L
    let j := q.2*L
    have vpos : 0<vertex v i j := by unfold vertex; positivity
    obtain ⟨s,sm,cap,drift⟩ := all A B3 _ vpos (dense q hq)
    obtain ⟨a,b,rfl⟩ := sm
    have aa : a<L := by
      have e := exp_bound a 2 (by decide)
      have z := Nat.mul_le_mul_left (2^a) (show 1≤(3:ℕ)^b by positivity)
      simp only [Nat.mul_one] at z
      omega
    have bb : b<L := by
      have e := exp_bound b 3 (by decide)
      have z := Nat.mul_le_mul_right (3^b) (show 1≤(2:ℕ)^a by positivity)
      simp only [Nat.one_mul] at z
      omega
    let w := (i+a,j+b)
    refine ⟨w,?_,?_⟩
    · change q.1*L≤i+a ∧ i+a<(q.1+1)*L ∧ q.2*L≤j+b ∧ j+b<(q.2+1)*L
      dsimp only [i,j]
      simp only [Nat.add_mul,Nat.one_mul]
      omega
    · change 1/(t:ℝ)≤
        |density A (vertex v (i+a+1) (j+b))-density A (vertex v (i+a) (j+b))|+
        |density A (vertex v (i+a) (j+b+1))-density A (vertex v (i+a) (j+b))|
      rw [xmove,ymove,vertex_add v i j a b]
      rcases drift with x|y
      · exact le_trans x (le_add_of_nonneg_right (abs_nonneg _))
      · exact le_trans y (le_add_of_nonneg_left (abs_nonneg _))

/-- When the exponent rectangle is sufficiently long, both upward and
downward variations are quadratic, with constants uniform over all B3 sets. -/
theorem both_directions (P : ℕ) (pp : 0<P) :
    ∃L t : ℕ,0<L ∧ 0<t ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v M : ℕ,0<v →
      24*L*t≤M → DenseCorners A P v M L →
      (M:ℝ)^2/(4*t)≤∑q∈square (M*L),rise (profile A v) q ∧
      (M:ℝ)^2/(4*t)≤∑q∈square (M*L),fall (profile A v) q := by
  obtain ⟨L,t,lp,tp,all⟩ := quadratic_energy P pp
  refine ⟨L,t,lp,tp,?_⟩
  intro A B3 v M vp size dense
  have energy := all A B3 v M vp dense
  have cap (i j : ℕ) : 0≤profile A v i j ∧ profile A v i j≤6 :=
    ⟨density_pos A _,density_bound A B3 _⟩
  obtain ⟨up,down⟩ := directional (profile A v) 6 cap (M*L) _ energy
  have tr : 0<(t:ℝ) := by exact_mod_cast tp
  have mr : (0:ℝ)≤M := Nat.cast_nonneg _
  have sz : 24*(L:ℝ)*t≤M := by exact_mod_cast size
  have margin := mul_le_mul_of_nonneg_left sz mr
  rw [Nat.cast_mul] at up down
  have U := mul_le_mul_of_nonneg_right up tr.le
  have D := mul_le_mul_of_nonneg_right down tr.le
  have id : ((M:ℝ)^2*(1/(t:ℝ)))*t=(M:ℝ)^2 := by field_simp [tr.ne']
  constructor <;> apply (div_le_iff₀ (by positivity)).mpr <;> nlinarith only [U,D,id,margin]

end Erdos41.SmoothDriftGrid
#print axioms Erdos41.SmoothDriftGrid.quadratic_energy
#print axioms Erdos41.SmoothDriftGrid.both_directions
