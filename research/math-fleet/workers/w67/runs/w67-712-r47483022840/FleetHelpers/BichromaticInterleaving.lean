import FleetHelpers.WeakBipartiteTradeoff

noncomputable section
namespace FleetHelpers.BichromaticInterleaving
open Finset WeakBipartiteSampling WeakBipartiteTradeoff

def A {m : ℕ} (i j k : Fin m) := decide (min i.val j.val≤k.val)
def B {m : ℕ} (i j k : Fin m) := decide (min j.val k.val<i.val)

theorem free (m : ℕ) : squareFree (@A m) (@B m) := by
  intro i k j l h
  simp only [A,B,decide_eq_true_eq] at h
  omega

def test (i j k : ℕ) : ℕ :=
  (if min i j ≤ k then 1 else 0)+(if min i j < k then 1 else 0)

theorem local_identity (i j k : ℕ) :
    test i j k+test j k i+test k i j+(if i=j then if j=k then 1 else 0 else 0)=4 := by
  rcases lt_trichotomy i j with h|h|h <;> rcases lt_trichotomy j k with h'|h'|h' <;>
    rcases lt_trichotomy k i with h''|h''|h''
  all_goals first | omega | (simp_all [test,min_def] <;> split_ifs <;> omega)

def integral {I : Type*} [Fintype I] (P : Law I) (f : I→I→I→ℝ) :=
  av P fun i=>av P fun j=>av P fun k=>f i j k

theorem cycle {I : Type*} [Fintype I] (P : Law I) (f : I→I→I→ℝ) :
    (integral P fun i j k=>f j k i)=integral P f :=
  (rotate P P (fun i j k=>f j k i)).symm

theorem mass_exact {m : ℕ} (P : Law (Fin m)) :
    3*(meanA P P A+meanB P P B)+(∑ i,(P.weight i)^3)=4 := by
  let f := fun (i j k : Fin m)=>(test i.val j.val k.val:ℝ)
  let dia := fun (i j k : Fin m)=>if i=j then if j=k then (1:ℝ) else 0 else 0
  have id (i j k : Fin m) : f i j k+f j k i+f k i j+dia i j k=4 := by
    dsimp [f,dia]
    simpa only [Fin.val_inj,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat] using
      congrArg (fun n : ℕ=>(n:ℝ)) (local_identity i.val j.val k.val)
  have h : (integral P fun i j k=>f i j k+f j k i+f k i j+dia i j k)=4 := by
    simp only [integral,id,const_av]
  have comb : (integral P fun i j k=>f i j k+f j k i+f k i j+dia i j k)=
      integral P f+(integral P fun i j k=> f j k i)+(integral P fun i j k=>f k i j)+integral P dia := by
    simp only [integral,add_av]
  have c2 : (integral P fun i j k=>f k i j)=integral P f :=
    (cycle P (fun i j k=>f j k i)).trans (cycle P f)
  have diag : integral P dia=∑ i,(P.weight i)^3 := by
    classical
    unfold integral av
    dsimp only [dia]
    apply sum_congr rfl
    intro i _
    simp [mul_ite,← mul_assoc,pow_succ]
  let g := fun i j k : Fin m=>((B k i j).toNat:ℝ)
  have eq (i j k : Fin m) : f i j k=((A i j k).toNat:ℝ)+g i j k := by
    dsimp [g,f,test,A,B]
    split_ifs <;> simp_all
  have mean : integral P f = meanA P P A+meanB P P B := by
    have z' : integral P g = meanB P P B := by
      change (integral P fun i j k=>((B k i j).toNat:ℝ))=meanB P P B
      exact (cycle P (fun i j k=>((B j k i).toNat:ℝ))).trans (cycle P _)
    have plus : integral P f=meanA P P A+integral P g := by
      simp only [integral,meanA,eq,add_av]
    rw [plus,z']
  rw [comb,cycle,c2,diag,mean] at h
  linarith only [h]

/-- With equal mass on each colour the crossing density differs from one half
by exactly one eighth of the collision probability for three samples. -/
theorem balanced_density {m : ℕ} (P : Law (Fin m)) :
    3*(1/2:ℝ)*(1/2)*((1/2)*meanA P P A+(1/2)*meanB P P B)=
    1/2-(∑ i,(P.weight i)^3)/8 := by
  have h := mass_exact P
  linarith only [h]

end FleetHelpers.BichromaticInterleaving
