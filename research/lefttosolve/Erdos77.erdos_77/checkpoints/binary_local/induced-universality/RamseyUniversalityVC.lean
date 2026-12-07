prelude
import RamseyUniversalityShattering
import Init.Data.AC

namespace Erdos77Universality

private theorem le_two_pow (a : Nat) : a+1≤2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

private theorem quadratic_budget (a : Nat) (large : 14≤a) : 12*((2*a+2)*(2*a+2))+4≤2^a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le large
  clear large
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    let q (i : Nat) := 12*((2*i+2)*(2*i+2))+4
    have step : q (14+(n+1))≤2*q (14+n) := by
      simp only [q,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
      omega
    have eq : 2*(2^(14+n))=2^(14+(n+1)) := by
      rw [show 14+(n+1)=(14+n)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans step (eq ▸ Nat.mul_le_mul_left 2 ih)

/-- For k at least 2^28 the growing-template criterion accommodates a core
of floor(log₂ k/2) vertices and one outsider for each binary core pattern. -/
theorem logarithmic_profile_budget (k : Nat) (hk : 2^28≤k) :
    let a := k.log2/2
    let h := a+2^a
    h≤k+1 ∧ ((k.log2+1)+(k.log2+1)*h)*((k.log2+1)*2)<(k-2)/2 := by
  let b := k.log2
  let a := b/2
  let t := 2^a
  have kn : k≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk)
  have lb : 28≤b := (Nat.le_log2 kn).mpr hk
  have ap : 14≤a := by dsimp [a]; omega
  have line : b+1≤2*a+2 := by dsimp [a]; omega
  have tcap : a+1≤t := le_two_pow a
  have twice : a+a≤b := by dsimp [a]; omega
  have square : t*t≤k := by
    dsimp [t]
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) twice) (Nat.log2_self_le kn)
  have big : 12*((2*a+2)*(2*a+2))+4≤t := quadratic_budget a ap
  have tpos : 0<t := Nat.pow_pos (by decide)
  have ht : 2*t≤t*t := Nat.mul_le_mul_right t (by omega : 2≤t)
  constructor
  · change a+t≤k+1
    omega
  · change ((b+1)+(b+1)*(a+t))*((b+1)*2)<(k-2)/2
    let w := 2*a+2
    have caph : 1+(a+t)≤3*t := by omega
    have q1 : (b+1)*(1+(a+t))≤w*(3*t) := Nat.mul_le_mul line caph
    have q2 : (b+1)*2≤w*2 := Nat.mul_le_mul_right 2 line
    have total := Nat.mul_le_mul q1 q2
    have shape : w*(3*t)*(w*2)=6*(w*w)*t := by
      rw [show (6 : Nat)=3*2 by decide]
      ac_rfl
    rw [Nat.mul_add,Nat.mul_one,shape] at total
    have quad := Nat.mul_le_mul_right t big
    change (12*(w*w)+4)*t≤t*t at quad
    rw [Nat.add_mul] at quad
    have mulshape : (12*(w*w))*t=2*(6*(w*w)*t) := by
      rw [show (12 : Nat)=2*6 by decide]
      ac_rfl
    rw [mulshape] at quad
    omega

/-- Every prescribed core graph of logarithmically growing order can be
selected so that every one of its adjacency patterns is attained by an actual
outside vertex, with the outsider vertices all distinct and their internal
graph freely prescribed. -/
theorem logarithmic_shattering {V : Type} (R : V → V → Bool) (k : Nat) (hk : 2^28≤k)
    (S : List V) (uniq : S.Nodup) (cap : ∀ c L, Mono R c S L → L.length≤k)
    (order : 2^((k-2)/2)≤S.length) (A : Fin (k.log2/2) → Fin (k.log2/2) → Bool)
    (B : Fin (2^(k.log2/2)) → Fin (2^(k.log2/2)) → Bool) :
    ∃ u : Fin (k.log2/2) → V, ∃ v : Fin (2^(k.log2/2)) → V,
      (∀ i,u i∈S) ∧ (∀ j,v j∈S) ∧ (∀ i j, i≠j → u i≠u j) ∧
      (∀ i j, i≠j → v i≠v j) ∧ (∀ i j, u i≠v j) ∧
      (∀ i j, i.val<j.val → R (u i) (u j)=A i j) ∧
      (∀ p : Fin (k.log2/2) → Bool, ∃ j, ∀ i, R (u i) (v j)=p i) ∧
      (∀ i j, i.val<j.val → R (v i) (v j)=B i j) := by
  let a := k.log2/2
  let P (i : Fin a) (j : Fin (2^a)) := column a j.val i.val
  let H := profileTemplate A P B
  have h := logarithmic_profile_budget k hk
  have kt : 0<k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk
  have hp : 0<a+2^a := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_left _ _)
  obtain ⟨e,mem,within,_,edges⟩ := pack_growing R k (a+2^a) 1 kt hp h.1
    (fun _ => H) S uniq cap h.2 order (by simp)
  have copy : Induced R H S := ⟨e 0,within 0,mem 0,edges 0⟩
  obtain ⟨u,v,um,vm,ui,vi,dis,old,cross,out⟩ := profiles_of_induced R A P B S copy
  refine ⟨u,v,um,vm,ui,vi,dis,old,?_,out⟩
  intro p
  obtain ⟨j,hj⟩ := all_columns a p
  exact ⟨j,fun i => (cross i j).trans (hj i)⟩

end Erdos77Universality
#print axioms Erdos77Universality.logarithmic_profile_budget
#print axioms Erdos77Universality.logarithmic_shattering
