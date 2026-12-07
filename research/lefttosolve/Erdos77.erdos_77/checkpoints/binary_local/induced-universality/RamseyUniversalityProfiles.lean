prelude
import RamseyUniversalityGrowing

namespace Erdos77Universality

/-- The prescribed base graph, cross-profile table, and outsider graph arranged
in that order on a single larger vertex set. -/
def profileTemplate {a b : Nat} (A : Fin a → Fin a → Bool)
    (P : Fin a → Fin b → Bool) (B : Fin b → Fin b → Bool) :
    Fin (a+b) → Fin (a+b) → Bool :=
  Fin.addCases (motive:=fun _ => Fin (a+b) → Bool)
    (fun i => Fin.addCases (motive:=fun _ => Bool) (A i) (P i))
    (fun j => Fin.addCases (motive:=fun _ => Bool) (fun i => P i j) (B j))

/-- A single selected core of a prescribed shape simultaneously realizes all b
specified adjacency columns. Both the core vertices and the outside vertices
are distinct, and the edges among the outside vertices are also prescribed. -/
theorem profiles_of_induced {V : Type} {a b : Nat} (R : V → V → Bool)
    (A : Fin a → Fin a → Bool) (P : Fin a → Fin b → Bool) (B : Fin b → Fin b → Bool)
    (S : List V) (existsCopy : Induced R (profileTemplate A P B) S) :
    ∃ u : Fin a → V, ∃ v : Fin b → V, (∀ i,u i∈S) ∧ (∀ j,v j∈S) ∧
      (∀ i j, i≠j → u i≠u j) ∧ (∀ i j, i≠j → v i≠v j) ∧
      (∀ i j, u i≠v j) ∧ (∀ i j, i.val<j.val → R (u i) (u j)=A i j) ∧
      (∀ i j, R (u i) (v j)=P i j) ∧ (∀ i j, i.val<j.val → R (v i) (v j)=B i j) := by
  obtain ⟨f,inj,inside,edges⟩ := existsCopy
  refine ⟨fun i => f (i.castAdd b),fun j => f (j.natAdd a),fun i => inside _,fun j => inside _,
    ?_,?_,?_,?_,?_,?_⟩
  · intro i j ij
    apply inj
    intro eq
    have v := congrArg (fun z : Fin (a+b) => z.val) eq
    exact ij (Fin.ext v)
  · intro i j ij
    apply inj
    intro eq
    have v := congrArg Fin.val eq
    change a+i.val=a+j.val at v
    exact ij (Fin.ext (Nat.add_left_cancel v))
  · intro i j
    apply inj
    intro eq
    have v := congrArg Fin.val eq
    change i.val=a+j.val at v
    omega
  · intro i j lt
    simpa only [profileTemplate,Fin.addCases_left] using edges (i.castAdd b) (j.castAdd b) lt
  · intro i j
    have lt : (i.castAdd b).val<(j.natAdd a).val := by change i.val<a+j.val; omega
    simpa only [profileTemplate,Fin.addCases_left,Fin.addCases_right] using edges (i.castAdd b) (j.natAdd a) lt
  · intro i j lt
    simpa only [profileTemplate,Fin.addCases_right] using edges (i.natAdd a) (j.natAdd a) (Nat.add_lt_add_left lt a)

set_option maxRecDepth 4096 in
/-- Explicit 37-vertex universality cutoff using the classical half exponent.
It permits a prescribed five-vertex graph plus all thirty-two possible
five-coordinate neighborhoods on thirty-two distinct outside vertices. -/
theorem thirty_seven_scale (k : Nat) (hk : 65536≤k) :
    ((k.log2+1)+(k.log2+1)*37)*((k.log2+1)*2)<(k-2)/2 := by
  let bits (b : Nat) := ((b+1)+(b+1)*37)*((b+1)*2)
  have grow (b : Nat) (hb : 16≤b) : 2*(bits b+1)+2≤2^b := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hb
    clear hb
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      have step : 2*(bits (16+(n+1))+1)+2≤2*(2*(bits (16+n)+1)+2) := by
        simp only [bits,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
        omega
      have eq : 2*(2^(16+n))=2^(16+(n+1)) := by
        rw [show 16+(n+1)=(16+n)+1 by omega,Nat.pow_succ,Nat.mul_comm]
      exact Nat.le_trans step (eq ▸ Nat.mul_le_mul_left 2 ih)
  have nz : k≠0 := by omega
  have b : 16≤k.log2 := (Nat.le_log2 nz).mpr hk
  have e := Nat.le_trans (grow _ b) (Nat.log2_self_le nz)
  change bits k.log2<(k-2)/2
  omega

end Erdos77Universality
#print axioms Erdos77Universality.profiles_of_induced
#print axioms Erdos77Universality.thirty_seven_scale
