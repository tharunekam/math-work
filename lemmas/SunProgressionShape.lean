import SunIdempotentPower
import SunProgressionWitnesses

/-! Local choice of the two restricted roots preceding the analytic sumset theorem. -/
namespace SunProgressionShape

/-- Choose one admissible first root and a varying second root K^(T*j).
The norm class left over is 1 modulo 4 and nonzero modulo the specified
odd factor. Positive powers of the squared step have a single residue modulo Q. -/
theorem choose_roots (h p Q : Nat) (primitive : h%4≠0)
    (large : 1<p) (odd : p%2=1) (positive : 0<Q) :
    ∃ K T u : Nat, (K=2 ∨ K=5) ∧ 0<T ∧ T≤Q ∧ (∃ a b : Nat, u=2^a*3^b) ∧
      (u^2+(K^2)^T+1)%4=h%4 ∧ (u^2+(K^2)^T)%p≠h%p ∧
      ∀ j, 0<j → ((K^2)^T)^j%Q=(K^2)^T%Q := by
  let K : Nat := if h%4=3 then 5 else 2
  let a : Nat := if h%4=1 then 2 else 1
  obtain ⟨T,ht,hq,stays⟩ := SunIdempotentPower.common_residue (K^2) Q positive
  let G := (K^2)^T
  have pick := SunProgressionWitnesses.available_odd_class (h:=h) (B:=G) large odd
    (decide (h%4=1))
  have pick' : (a^2+G)%p≠h%p ∨ ((3*a)^2+G)%p≠h%p := by
    simpa only [a,decide_eq_true_eq] using pick
  obtain ⟨u, choice, avoids⟩ : ∃ u, (u=a ∨ u=3*a) ∧ (u^2+G)%p≠h%p := by
    rcases pick' with left | right
    · exact ⟨a,Or.inl rfl,left⟩
    · exact ⟨3*a,Or.inr rfl,right⟩
  have first : ∃ i j : Nat, u=2^i*3^j := by
    rcases choice with rfl | rfl <;> by_cases tag : h%4=1 <;> simp only [a,tag,↓reduceIte]
    · exact ⟨1,0,rfl⟩
    · exact ⟨0,0,rfl⟩
    · exact ⟨1,1,rfl⟩
    · exact ⟨0,1,rfl⟩
  have square : u^2%4=if h%4=1 then 0 else 1 := by
    rcases choice with rfl | rfl <;> by_cases tag : h%4=1 <;> simp [a,tag]
  have base : G%4=if h%4=3 then 1 else 0 := by
    cases T with
    | zero => omega
    | succ t => by_cases tag : h%4=3 <;>
        simp [G,K,tag,Nat.pow_mod _ (t+1) 4]
  have four : (u^2+G+1)%4=h%4 := by
    rw [Nat.add_mod (u^2+G), Nat.add_mod (u^2),square,base]
    have bound := Nat.mod_lt h (by decide : 0<4)
    split <;> split <;> omega
  have tag : K=2 ∨ K=5 := by dsimp [K]; split <;> simp
  exact ⟨K,T,u,tag,ht,hq,first,four,avoids,fun j hj => by
    rw [← Nat.pow_mul]; exact stays j hj⟩

end SunProgressionShape
