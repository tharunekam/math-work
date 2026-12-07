prelude
import RamseyUniversalityVC
import Init.Data.AC

namespace Erdos77Universality

/-- The explicit growing core size; floor(log₂ k) minus twice its logarithm
and an absolute additive constant. -/
def coreSize (k : Nat) := k.log2-2*((k.log2+1).log2+1)-4

private theorem half_exponential (x : Nat) (hx : 6≤x) : 2*x+2<2^(x-2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have eq : 6+(n+1)-2=(6+n-2)+1 := by omega
    rw [eq,Nat.pow_succ]
    omega

theorem core_budget (k : Nat) (hk : 4096≤k) :
    let a := coreSize k
    let h := a+2^a
    h≤k+1 ∧ ((k.log2+1)+(k.log2+1)*h)*((k.log2+1)*2)<(k-2)/2 := by
  let b := k.log2
  let w := b+1
  let l := w.log2+1
  let a := coreSize k
  let t := 2^a
  let z := 2^l
  have kn : k≠0 := by omega
  have blarge : 12≤b := (Nat.le_log2 kn).mpr hk
  have bn : w≠0 := Nat.succ_ne_zero _
  have largepow := half_exponential (b/2) (by omega)
  have close : w<2^(b/2-2) := Nat.lt_of_le_of_lt (by dsimp [w]; omega) largepow
  have lb : w.log2 < b/2-2 := (Nat.log2_lt bn).mpr close
  have eq : a+2*l+4=b := by dsimp [a,coreSize,b,w,l] at *; omega
  have wz : w≤z := Nat.le_of_lt ((Nat.log2_lt bn).mp (Nat.lt_succ_self _))
  have tpos : 0<t := Nat.pow_pos (by decide)
  have zpos : 0<z := Nat.pow_pos (by decide)
  have kexp := Nat.log2_self_le kn
  have combined : (t*(z*z))*16=2^b := by
    have zl : z*z=2^(2*l) := by
      change 2^l*2^l=2^(2*l)
      rw [←Nat.pow_add,show l+l=2*l by omega]
    rw [zl,show (16 : Nat)=2^4 by decide]
    change (2^a*2^(2*l))*2^4=2^b
    rw [←Nat.pow_add,←Nat.pow_add,eq]
  have full : (t*(z*z))*16≤k := combined ▸ kexp
  have za : 1≤z*z := Nat.mul_pos zpos zpos
  have tt : t≤t*(z*z) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left t za
  have ht : a≤t := Nat.le_of_lt Nat.lt_two_pow_self
  constructor
  · change a+t≤k+1
    omega
  · change (w+w*(a+t))*(w*2)<(k-2)/2
    have first : w*(1+(a+t))≤z*(3*t) := Nat.mul_le_mul wz (by omega)
    have prod := Nat.mul_le_mul first (Nat.mul_le_mul_right 2 wz)
    rw [Nat.mul_add,Nat.mul_one] at prod
    have eq6 : z*(3*t)*(z*2)=6*(t*(z*z)) := by
      rw [show (6 : Nat)=3*2 by decide]; ac_rfl
    rw [eq6] at prod
    omega

/-- Every pattern on a core of size b−2⌊log₂(b+1)⌋−6, b=⌊log₂ k⌋, is
realized simultaneously, with arbitrary core and outsider internal graphs. -/
theorem near_full_log_shattering {V : Type} (R : V → V → Bool) (k : Nat) (hk : 4096≤k)
    (S : List V) (uniq : S.Nodup) (cap : ∀ c L, Mono R c S L → L.length≤k)
    (order : 2^((k-2)/2)≤S.length) (A : Fin (coreSize k) → Fin (coreSize k) → Bool)
    (B : Fin (2^(coreSize k)) → Fin (2^(coreSize k)) → Bool) :
    ∃ u : Fin (coreSize k) → V, ∃ v : Fin (2^(coreSize k)) → V,
      (∀ i,u i∈S) ∧ (∀ j,v j∈S) ∧ (∀ i j, i≠j → u i≠u j) ∧
      (∀ i j, i≠j → v i≠v j) ∧ (∀ i j, u i≠v j) ∧
      (∀ i j, i.val<j.val → R (u i) (u j)=A i j) ∧
      (∀ p : Fin (coreSize k) → Bool, ∃ j, ∀ i, R (u i) (v j)=p i) ∧
      (∀ i j, i.val<j.val → R (v i) (v j)=B i j) := by
  let a := coreSize k
  let P (i : Fin a) (j : Fin (2^a)) := column a j.val i.val
  let H := profileTemplate A P B
  have h := core_budget k hk
  have hp : 0<a+2^a := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_left _ _)
  obtain ⟨e,mem,within,_,edges⟩ := pack_growing R k (a+2^a) 1 (by omega) hp h.1
    (fun _ => H) S uniq cap h.2 order (by simp)
  have copy : Induced R H S := ⟨e 0,within 0,mem 0,edges 0⟩
  obtain ⟨u,v,um,vm,ui,vi,dis,old,cross,out⟩ := profiles_of_induced R A P B S copy
  refine ⟨u,v,um,vm,ui,vi,dis,old,?_,out⟩
  intro p
  obtain ⟨j,hj⟩ := all_columns a p
  exact ⟨j,fun i => (cross i j).trans (hj i)⟩

end Erdos77Universality
#print axioms Erdos77Universality.core_budget
#print axioms Erdos77Universality.near_full_log_shattering
