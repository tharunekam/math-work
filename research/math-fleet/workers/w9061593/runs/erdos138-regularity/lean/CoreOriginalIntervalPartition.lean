module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.Omega
public import Init.ByCases

public section

namespace E138Regularity.PhysicalProbeSampling

/-- Split the entire interval [0,N) into actual contiguous cells of
width at least K. The unique final cell absorbs the remainder, and its
width is still strictly less than twice K. -/
theorem core_original_interval_partition (N K : Nat) (kp : 0<K) (fit : K≤N) :
    ∃ len : Fin (N/K) → Nat,
      (∀ b, K≤len b ∧ len b<2*K ∧ b.val*K+len b≤N) ∧
      (∀ z w : (b : Fin (N/K)) × Fin (len b),
        z.1.val*K+z.2.val=w.1.val*K+w.2.val → z=w) ∧
      ∀ t, t<N → ∃ z : (b : Fin (N/K)) × Fin (len b), z.1.val*K+z.2.val=t := by
  let B := N/K
  have positive : 1≤B := (Nat.le_div_iff_mul_le kp).mpr (by simpa using fit)
  have euclid (x : Nat) : (x/K)*K+x%K=x := by
    rw [Nat.mul_comm (x/K) K]
    exact Nat.div_add_mod x K
  have de : B*K+N%K=N := euclid N
  let len (b : Fin B) := if b.val+1=B then K+N%K else K
  have lastEnd (b : Fin B) (last : b.val+1=B) : b.val*K+len b=N := by
    have eq : len b=K+N%K := by simp [len,last]
    rw [eq,←Nat.add_assoc,←Nat.succ_mul]
    change (b.val+1)*K+N%K=N
    rw [last]
    exact de
  have size (b : Fin B) : K≤len b ∧ len b<2*K ∧ b.val*K+len b≤N := by
    have rem := Nat.mod_lt N kp
    by_cases last : b.val+1=B
    · have eq := lastEnd b last
      have val : len b=K+N%K := by simp [len,last]
      omega
    · have val : len b=K := by simp [len,last]
      have bound := Nat.mul_le_mul_right K b.isLt
      rw [Nat.succ_mul] at bound
      omega
  refine ⟨len,size,?_,?_⟩
  · intro z w same
    obtain ⟨i,u⟩ := z
    obtain ⟨j,v⟩ := w
    change i.val*K+u.val=j.val*K+v.val at same
    have earlier (a b : Fin B) (x : Fin (len a)) (y : Fin (len b))
        (lt : a.val<b.val) : a.val*K+x.val<b.val*K+y.val := by
      have last : a.val+1≠B := by have h := b.isLt; omega
      have hx : x.val<K := by simpa only [len,if_neg last] using x.isLt
      have inc := Nat.mul_le_mul_right K lt
      rw [Nat.succ_mul] at inc
      omega
    have eq : i=j := by
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with low|sameIndex|high
      · exact False.elim ((Nat.ne_of_lt (earlier i j u v low)) same)
      · exact sameIndex
      · exact False.elim ((Nat.ne_of_lt (earlier j i v u high)) same.symm)
    subst j
    have eqU : u=v := Fin.ext (Nat.add_left_cancel same)
    cases eqU
    rfl
  · intro t ht
    by_cases full : t<B*K
    · let b : Fin B := ⟨t/K,(Nat.div_lt_iff_lt_mul kp).mpr full⟩
      let j : Fin (len b) := ⟨t%K,Nat.lt_of_lt_of_le (Nat.mod_lt t kp) (size b).1⟩
      exact ⟨⟨b,j⟩,euclid t⟩
    · let b : Fin B := ⟨B-1,by omega⟩
      have last : b.val+1=B := by dsimp only [b]; omega
      have upper := lastEnd b last
      have low : b.val*K≤t := Nat.le_trans (Nat.mul_le_mul_right K (Nat.le_of_lt b.isLt)) (Nat.le_of_not_gt full)
      let j : Fin (len b) := ⟨t-b.val*K,by omega⟩
      exact ⟨⟨b,j⟩,Nat.add_sub_of_le low⟩

end E138Regularity.PhysicalProbeSampling
