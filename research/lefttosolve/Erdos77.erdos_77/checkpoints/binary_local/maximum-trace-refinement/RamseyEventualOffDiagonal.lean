import RamseyRationalJump
import RamseyProfileArithmetic

namespace Erdos77Traces

open SimpleGraph

/-- Every attainable rational half-degree level p/q enforces a full
eventual fixed-distance profile. The two strict integer hypotheses say
a/b < 1-q/p and u/v < (p/q)(a/b)^(s+1). -/
theorem eventual_off_diagonal_profile (p q a b u v s : ℕ)
    (pq : q<p) (qpos : 0<q) (bpos : 0<b)
    (density : a*p<b*(p-q)) (margin : u*(q*b^(s+1))<v*(p*a^(s+1))) :
    ∃ K : ℕ, ∀ k≥K,
      p*(diagonalRamsey k-1)≤q*((diagonalRamsey (k+1)-2)/2) →
      u*(diagonalRamsey k-1)≤v*(classicalRamsey (k-(s+1)) (k+1)-1) := by
  let r := s+1
  let t := (b+1)*r
  let m := p*t
  let d := (p-q)*t
  let P := p*a^r
  let Q := q*b^r
  let coef := d.choose r+(q*t)*d.choose s
  let E := b^r*((q*m)*coef)
  let K := 256+32*m+r+v*E+1
  have posT : 0<t := Nat.mul_pos (by omega) (by dsimp [r]; omega)
  have rm : r≤m := by
    have rt : r≤t := by dsimp [t]; rw [Nat.add_mul,Nat.one_mul]; omega
    have tm : t≤m := by
      simpa only [m,Nat.one_mul] using Nat.mul_le_mul_right t (show 1≤p by omega)
    omega
  have choosepos : 0<m.choose r := Nat.choose_pos rm
  have sample : a^r*m.choose r≤b^r*d.choose r :=
    Erdos77OffProfile.fixed_fraction p q a b t r pq density (Nat.le_refl _)
  refine ⟨K,?_⟩
  intro k hk jump
  have big : 256≤k := by dsimp [K] at hk; omega
  have pins : m≤k/32+1 := by dsimp [K] at hk; omega
  have sr : s+1≤k := by dsimp [K,r] at hk; omega
  have raw := rational_jump_profile k p q t s big pq.le qpos posT pins sr jump
  let D := diagonalRamsey k-1
  let B := classicalRamsey (k-r) (k+1)-1
  change p*D*d.choose r≤q*m.choose r*B+(q*m)*coef at raw
  have l := Nat.mul_le_mul_left (p*D) sample
  have h := Nat.mul_le_mul_left (b^r) raw
  have e1 : (p*D)*(a^r*m.choose r)=(P*D)*m.choose r := by dsimp [P]; ac_rfl
  have e2 : (p*D)*(b^r*d.choose r)=b^r*(p*D*d.choose r) := by ac_rfl
  have e3 : b^r*(q*m.choose r*B)=(Q*B)*m.choose r := by dsimp [Q]; ac_rfl
  rw [e1,e2] at l
  rw [Nat.mul_add (b^r) (q*m.choose r*B) ((q*m)*coef),e3] at h
  change b^r*(p*D*d.choose r)≤(Q*B)*m.choose r+E at h
  have ecap : E≤E*m.choose r := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left E (show 1≤m.choose r by omega)
  have whole : (P*D)*m.choose r≤(Q*B+E)*m.choose r := by
    rw [Nat.add_mul]
    omega
  have normalized := Nat.le_of_mul_le_mul_right whole choosepos
  have core := Erdos77Bounds.le_diagonalRamsey k
  have room : v*E≤D := by dsimp [D]; dsimp [K] at hk; omega
  exact Erdos77OffProfile.remove_fixed_cost u v P Q D B E (Nat.mul_pos qpos (Nat.pow_pos bpos))
    margin normalized room

/-- Concrete rate consequences requiring only the two actual diagonal
numbers as input. Both off-diagonal conclusions hold at the same index. -/
theorem fourfold_eventually_forces :
    ∃ K : ℕ, ∀ k≥K,4*diagonalRamsey k≤diagonalRamsey (k+1) →
      49*(diagonalRamsey k-1)≤100*(classicalRamsey (k-2) (k+1)-1) ∧
      6*(diagonalRamsey k-1)≤25*(classicalRamsey (k-3) (k+1)-1) := by
  obtain ⟨K₂,h₂⟩ := eventual_off_diagonal_profile 2 1 99 200 49 100 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨K₃,h₃⟩ := eventual_off_diagonal_profile 2 1 99 200 6 25 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨max K₂ K₃,?_⟩
  intro k hk big
  have jump : 2*(diagonalRamsey k-1)≤1*((diagonalRamsey (k+1)-2)/2) := by omega
  exact ⟨h₂ k ((le_max_left ..).trans hk) jump,h₃ k ((le_max_right ..).trans hk) jump⟩

theorem threefold_eventually_forces :
    ∃ K : ℕ, ∀ k≥K,3*diagonalRamsey k≤diagonalRamsey (k+1) →
      4*(diagonalRamsey k-1)≤25*(classicalRamsey (k-2) (k+1)-1) ∧
      (diagonalRamsey k-1)≤20*(classicalRamsey (k-3) (k+1)-1) := by
  obtain ⟨K₂,h₂⟩ := eventual_off_diagonal_profile 3 2 33 100 4 25 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨K₃,h₃⟩ := eventual_off_diagonal_profile 3 2 33 100 1 20 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨max K₂ K₃,?_⟩
  intro k hk big
  have jump : 3*(diagonalRamsey k-1)≤2*((diagonalRamsey (k+1)-2)/2) := by omega
  exact ⟨h₂ k ((le_max_left ..).trans hk) jump,
    by simpa only [Nat.one_mul] using h₃ k ((le_max_right ..).trans hk) jump⟩

end Erdos77Traces

#print axioms Erdos77Traces.eventual_off_diagonal_profile

#print axioms Erdos77Traces.fourfold_eventually_forces
#print axioms Erdos77Traces.threefold_eventually_forces
