import RamseyRowGramEnergy

namespace Erdos77RowBalls

open Erdos77Conference

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem finite_gram_bounds {N s B E Z first second : ℤ}
    (order : 4≤N) (slack : 0≤s) (near : s≤N) (gap : s=4*B+1-N)
    (en : 0≤E) (zn : 0≤Z) (identity : 4*Z+3*E=N*(N-1)*s)
    (h₁ : first≤2*E+2*N)
    (h₂ : second≤N^3+4*(N^2*(s+3)^2+2*N*E+16*B*Z)) :
    first≤2*(s+1)*N^2 ∧ second≤32*(s+1)*N^3 := by
  have np : 0≤N:=by omega
  have bu : 4*B≤2*N:=by omega
  have off : 4*(s+3)≤7*N:=by omega
  have ns:=mul_nonneg np slack
  have nn : N≤N^2:=by nlinarith only [mul_nonneg np (show 0≤N-1 by omega)]
  have enb : 3*E≤N^2*s:=by nlinarith only [identity,zn,ns]
  have zeb : 4*Z≤N^2*s:=by nlinarith only [identity,en,ns]
  have p:=mul_le_mul_of_nonneg_right off (mul_nonneg (sq_nonneg N) (show 0≤s+3 by omega))
  have b:=mul_le_mul_of_nonneg_right bu zn
  have t:=mul_le_mul_of_nonneg_right enb np
  have z:=mul_le_mul_of_nonneg_right zeb np
  have bign : 0≤N^3:=pow_nonneg np 3
  have sBig:=mul_nonneg slack bign
  have sSq:=mul_nonneg slack (sq_nonneg N)
  constructor <;> nlinarith only [h₁,h₂,nn,enb,t,z,p,b,bign,sBig,sSq]

private theorem one_gram_bounds {N B E Z first second : ℤ}
    (order : 4≤N) (gap : N=4*B)
    (en : 0≤E) (zn : 0≤Z) (identity : 4*Z+3*E=N*(N-1))
    (h₁ : first≤2*E+2*N)
    (h₂ : second≤N^3+4*(N^2*4+2*N*E+16*B*Z)) :
    first≤2*N^2 ∧ second≤12*N^3 := by
  have np : 0≤N:=by omega
  have enb : 3*E≤N^2:=by nlinarith only [identity,zn,np]
  have zeb : 4*Z≤N^2:=by nlinarith only [identity,en,np]
  have t:=mul_le_mul_of_nonneg_right enb np
  have z:=mul_le_mul_of_nonneg_right zeb np
  have offset:=mul_le_mul_of_nonneg_right order (sq_nonneg N)
  have n2:=mul_le_mul_of_nonneg_right order np
  have bz:=congrArg (fun x : ℤ=>x*Z) gap
  constructor <;> nlinarith only [h₁,h₂,enb,t,z,offset,n2,bz]

/-- Full neighborhood row correlations of every k-avoider, with constants
depending only on the additive order slack in the conference inequality. -/
theorem avoider_gram_moments (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B s : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : 4≤Fintype.card V)
    (near : s≤Fintype.card V) (gap : (s:ℤ)=4*(B:ℤ)+1-Fintype.card V) :
    (∑u : V,∑v : V,openGram G u v)≤2*((s:ℤ)+1)*(Fintype.card V:ℤ)^2 ∧
    (∑u : V,∑v : V,(openGram G u v)^2)≤32*((s:ℤ)+1)*(Fintype.card V:ℤ)^3 := by
  have nz:=edge_deficit_nonneg G hk bp cap red blue
  have id:=conference_deficit_identity G B
  rw [←gap] at id
  have raw:=openGram_energy_raw G (s:ℤ) (((s:ℤ)+3)^2) gap
    (by nlinarith only [Int.natCast_nonneg s]) (by nlinarith only [Int.natCast_nonneg s]) nz
  exact finite_gram_bounds (by exact_mod_cast order) (Int.natCast_nonneg s)
    (by exact_mod_cast near) gap (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    (Finset.sum_nonneg (fun u _=>Finset.sum_nonneg (fun v _=>nz u v))) id
    (openGram_first_raw G) raw

/-- Sharper complete moment bounds one vertex below conference order. -/
theorem one_below_gram_moments (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B) :
    (∑u : V,∑v : V,openGram G u v)≤2*(Fintype.card V:ℤ)^2 ∧
    (∑u : V,∑v : V,(openGram G u v)^2)≤12*(Fintype.card V:ℤ)^3 := by
  have nz:=edge_deficit_nonneg G hk bp cap red blue
  have orderZ : (Fintype.card V:ℤ)=4*(B:ℤ):=by exact_mod_cast order
  have gap : (1:ℤ)=4*(B:ℤ)+1-Fintype.card V:=by omega
  have id:=conference_deficit_identity G B
  rw [←gap,mul_one] at id
  have raw:=openGram_energy_raw G 1 4 gap (by decide) (by decide) nz
  exact one_gram_bounds (by omega) orderZ (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    (Finset.sum_nonneg (fun u _=>Finset.sum_nonneg (fun v _=>nz u v))) id
    (openGram_first_raw G) raw

end Erdos77RowBalls

#print axioms Erdos77RowBalls.avoider_gram_moments
#print axioms Erdos77RowBalls.one_below_gram_moments
