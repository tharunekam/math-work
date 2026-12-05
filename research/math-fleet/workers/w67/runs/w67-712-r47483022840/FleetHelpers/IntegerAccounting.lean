import FleetHelpers.FiniteMultipartiteError
import FleetHelpers.IntegerSink

noncomputable section
namespace FleetHelpers.IntegerAccounting
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry mass)
open FleetHelpers.IntegerSink (degree)
open FleetHelpers.FiniteMultipartite (Face)
variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]

def size (c : V→B) (j : B) : ℕ := (univ.filter (fun i=>c i=j)).card

omit [Fintype B] [DecidableEq B] in
theorem flags (p : V→Prop) [DecidablePred p] :
    ∑ i,flag (p i)=((univ.filter p).card:ℝ) := by
  classical
  calc
    _ = ∑ i∈univ.filter p,(1:ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : p i <;> simp [flag,h]
    _ = _ := by simp

omit [Fintype B] in
theorem uniform_size (c : V→B) (j : B) :
    mass c (fun _=>(1:ℝ)/Fintype.card V) j=(size c j:ℝ)/Fintype.card V := by
  unfold mass
  rw [← mul_sum,flags]
  simp [size,div_eq_mul_inv,mul_comm]

omit [Fintype B] [DecidableEq B] in
theorem uniform_degree (r : V→V→Prop) (i : V) :
    outMass r (fun _=>(1:ℝ)/Fintype.card V) i=(degree r i:ℝ)/Fintype.card V := by
  classical
  unfold outMass
  rw [← mul_sum,flags]
  simp [degree,div_eq_mul_inv,mul_comm]

theorem size_sum (c : V→B) : ∑ j,size c j=Fintype.card V := by
  classical
  have g := BlockOrientation.group_sum c (fun _=>(1:ℝ)) (fun _=>1)
  simp only [one_mul,mul_one,BlockOrientation.mass] at g
  simp only [one_mul,flags] at g
  simp [size] at g ⊢
  exact_mod_cast g.symm

variable [DecidableEq V]

/-- Exact pair identity and the integer cubic inequality for an arbitrary
uniform family represented by the directed multipartite pattern. -/
theorem accounting (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (c : V→B) (r : V→V→Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i)
    (sub : ∀ i j k,({i,j,k}:Finset V)∈H → Face c r i j k) (hn : 0<Fintype.card V) :
    (2*(∑ i,(degree r i:ℤ))+(∑ j,(size c j:ℤ)^2)=(Fintype.card V:ℤ)^2) ∧
    (6*(H.card:ℤ)+3*(∑ i,(degree r i:ℤ))+3*(∑ i,(degree r i:ℤ)^2)+(∑ j,(size c j:ℤ)^3)≤
      (Fintype.card V:ℤ)^3) := by
  classical
  let N : ℝ := Fintype.card V
  let w := fun _ : V=>(1:ℝ)/Fintype.card V
  have positive : 0<N := by exact_mod_cast hn
  have nz : N≠0 := positive.ne'
  have unit : ∑ i,w i=1 := by simp [w,div_eq_mul_inv,show (Fintype.card V:ℝ)≠0 from nz]
  have sz (j : B) : mass c w j=(size c j:ℝ)/N := uniform_size c j
  have dg (i : V) : outMass r w i=(degree r i:ℝ)/N := uniform_degree r i
  have s2 : N^2*(∑ j,(mass c w j)^2)=∑ j,(size c j:ℝ)^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro j _; rw [sz]; field_simp
  have s3 : N^3*(∑ j,(mass c w j)^3)=∑ j,(size c j:ℝ)^3 := by
    rw [mul_sum]; apply sum_congr rfl; intro j _; rw [sz]; field_simp
  have d1 : N^2*(∑ i,w i*outMass r w i)=∑ i,(degree r i:ℝ) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; rw [dg]; change N^2*(1/N*(_/N))=_; field_simp
  have d2 : N^3*(∑ i,w i*(outMass r w i)^2)=∑ i,(degree r i:ℝ)^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; rw [dg]; change N^3*(1/N*(_/N)^2)=_; field_simp
  have pair := congrArg (fun z : ℝ=>N^2*z) (BlockOrientation.pair_identity c r asym inside across w unit)
  have sc := congrArg (fun z : ℝ=>N^3*z) (BlockOrientation.score_identity c r asym inside w unit)
  dsimp only at pair sc
  rw [mul_left_comm (N^2) 2,d1,mul_sub,mul_one,s2] at pair
  rw [mul_sub,mul_sub,mul_one,s3,mul_left_comm (N^3) 3,d2] at sc
  let A := univ.filter (fun t : V×V=>r t.1 t.2)
  have loops (p : V×V) (hp : p∈A) : p.1≠p.2 :=
    fun h=>inside (congrArg c h) (mem_filter.mp hp).2
  have reps (p : V×V) (hp : p∈A) : Face c r p.1 p.1 p.2 ∧ Face c r p.1 p.2 p.1 ∧ Face c r p.2 p.1 p.1 := by
    have h : r p.1 p.2 := (mem_filter.mp hp).2
    have rev : ¬r p.2 p.1 := asym h
    have cneq : c p.1≠c p.2 := fun same=>inside same h
    have norefl : ¬r p.1 p.1 := inside rfl
    simp [Face,cneq,Ne.symm cneq,rev,norefl]
  have count := RepeatedWords.augmented H hu (Face c r) sub A loops reps
  have countR : (6:ℝ)*H.card+3*(A.card:ℝ)≤
      ((univ.filter (fun t : V×V×V=>Face c r t.1 t.2.1 t.2.2)).card:ℝ) := by exact_mod_cast count
  have pairs := FiniteMultipartiteError.pair_count r hn
  change N^2*(∑ i,w i*outMass r w i)=(A.card:ℝ) at pairs
  rw [d1] at pairs
  have words := FiniteMultipartite.uniform_count (Face c r) hn
  change N^3*score (entry c r) w=_ at words
  rw [← pairs,← words,sc] at countR
  constructor
  · have real : 2*(∑ i,(degree r i:ℝ))+(∑ b,(size c b:ℝ)^2)=N^2 := by linarith only [pair]
    exact_mod_cast real
  · have real : 6*(H.card:ℝ)+3*(∑ i,(degree r i:ℝ))+3*(∑ i,(degree r i:ℝ)^2)+
        (∑ j,(size c j:ℝ)^3)≤N^3 := by linarith only [countR]
    exact_mod_cast real

#print axioms size_sum
#print axioms accounting
end FleetHelpers.IntegerAccounting
