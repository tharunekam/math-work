import ExactNextWeight

namespace AdjacentMoments

theorem skip_of_even {q k y} (hy : Extends q k y)
    (he : ∃ a, y=q 1+2^(k+1)*a) (ho : ∃ b, q 2=2*b+1) : Extends q (k+1) y := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := ho
  cases hy with
  | done => exact .done _ _
  | skip h => exact h
  | take h =>
    obtain ⟨n,hn⟩ := extension_residue h
    have ht : 2^k*(2*a)=2^k*(2*(b+n)+1) := by
      simp only [insertWeight, Nat.one_mul, Nat.pow_succ] at ha hn
      rw [hb] at hn
      grind
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) ht
    omega

/-- A completed low word is forced for any larger target with the same residue. -/
theorem extend_matching_word (bs : List Bool) {q : State} {k y}
    (ho : ∃ b, q 2=2*b+1) (hy : Extends q k y)
    (hm : ∃ a, y=applyBits q k bs 1+2^(k+bs.length)*a) :
    Extends (applyBits q k bs) (k+bs.length) y := by
  induction bs generalizing q k with
  | nil => simpa [applyBits] using hy
  | cons b bs ih =>
    obtain ⟨a,ha⟩ := hm
    have pe : 2^(k+(b::bs).length)=2^(k+1)*2^bs.length := by
      rw [List.length_cons, show k+(bs.length+1)=k+1+bs.length by omega,Nat.pow_add]
    rw [pe] at ha
    have hk : k+(b::bs).length=k+1+bs.length := by simp; omega
    rw [hk]
    cases b with
    | false =>
      change Extends (applyBits q (k+1) bs) _ _
      obtain ⟨n,hn⟩ := extension_residue (ordinary_list_extends bs q (k+1))
      change y=applyBits q (k+1) bs 1+_ at ha
      apply ih ho (skip_of_even hy ⟨n+2^bs.length*a,by grind⟩ ho)
      exact ⟨a,by simpa only [Nat.pow_add] using ha⟩
    | true =>
      change Extends (applyBits (insertWeight q k) (k+1) bs) _ _
      obtain ⟨b,hb⟩ := ho
      obtain ⟨n,hn⟩ := extension_residue (ordinary_list_extends bs (insertWeight q k) (k+1))
      change y=applyBits (insertWeight q k) (k+1) bs 1+_ at ha
      have hg : Extends (insertWeight q k) (k+1) y := by
        apply exact_next_weight hy (a:=b+n+2^bs.length*a) (b:=b) _ hb
        simp only [insertWeight,Nat.one_mul,Nat.pow_succ] at hn ha
        rw [hb] at hn
        grind
      have hnq : ∃ d, insertWeight q k 2=2*d+1 := by
        refine ⟨b+2^k*q 3,?_⟩
        simp [insertWeight,hb]; grind
      apply ih hnq hg
      exact ⟨a,by simpa only [Nat.pow_add] using ha⟩

#print axioms extend_matching_word
end AdjacentMoments
