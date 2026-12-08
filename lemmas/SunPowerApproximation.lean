prelude
import Init.Grind
import Init.Classical
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow
import Init.Data.List.Nat.Range
import Init.Data.List.Perm

namespace SunMultiplicative

private theorem bracket {x : Nat} (hx : 0<x) :
    ∃ e, 5^e≤x ∧ x<5^(e+1) := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h : x=0
    · exact ⟨0,by simp [h],by simp [h]⟩
    obtain ⟨e,lo,up⟩ := ih (by omega)
    by_cases still : x+1<5^(e+1)
    · exact ⟨e,by omega,still⟩
    · refine ⟨e+1,by omega,?_⟩
      have pos : 0<5^(e+1) := Nat.pow_pos (by decide)
      rw [Nat.pow_succ 5 (e+1)]
      omega

private theorem repetition (m : Nat) (f : Nat → Nat) (bound : ∀i, f i<m) :
    ∃ i j, i<j ∧ f i=f j := by
  apply Classical.byContradiction
  intro no
  have inj : ∀ i j, f i=f j → i=j := by
    intro i j e
    by_cases eq : i=j
    · exact eq
    by_cases lt : i<j
    · exact False.elim (no ⟨i,j,lt,e⟩)
    · exact False.elim (no ⟨j,i,by omega,e.symm⟩)
  have nd : ((List.range (m+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun n h => n (inj _ _ h))
  have sub : (List.range (m+1)).map f ⊆ List.range m := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (bound i)
  have hc := nd.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at hc
  omega

private theorem ratio_weaken {s L x y : Nat} (hL : L≤s) (hy : 0<y)
    (h : s*x < (s+1)*y) : L*x < (L+1)*y := by
  by_cases hxy : x≤y
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left L hxy) (by rw [Nat.add_mul]; simp; omega)
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (by omega : y≤x)
  rw [hw,Nat.mul_add,Nat.add_mul,Nat.one_mul] at h ⊢
  have hs := Nat.mul_le_mul_right w hL
  omega

private theorem same_bin {L s X Y A B : Nat} (hL : 0<L) (hs : L≤s)
    (hY : 0<Y) (hB : 0<B) (hA : 0<A) (hu : L*X<(s+1)*Y) (hl : s*B≤L*A) :
    L*(X*B) < (L+1)*(A*Y) := by
  apply ratio_weaken hs (Nat.mul_pos hA hY)
  apply Nat.lt_of_mul_lt_mul_left (a:=L)
  calc
    L*(s*(X*B)) = (s*B)*(L*X) := by ac_rfl
    _ < (s*B)*((s+1)*Y) := Nat.mul_lt_mul_of_pos_left hu (Nat.mul_pos (by omega) hB)
    _ ≤ (L*A)*((s+1)*Y) := Nat.mul_le_mul_right _ hl
    _ = L*((s+1)*(A*Y)) := by ac_rfl

/-- Purely integral homogeneous approximation with independently enforceable
lower bounds on both exponents. -/
theorem near_unity (L B : Nat) (hL : 0<L) :
    ∃ u v, B<u ∧ B<v ∧ L*3^u<(L+1)*5^v ∧ L*5^v<(L+1)*3^u := by
  let h := 2*(B+1)
  let X i := 3^(h*i)
  have Xpos i : 0<X i := Nat.pow_pos (by decide)
  let e i := Classical.choose (bracket (Xpos i))
  let Y i := 5^(e i)
  have Ypos i : 0<Y i := Nat.pow_pos (by decide)
  have rangeE i : Y i ≤ X i ∧ X i < Y i*5 := by
    exact (Nat.pow_succ 5 (e i)) ▸ Classical.choose_spec (bracket (Xpos i))
  let digit i := (L*X i)/(Y i)
  have upper i : digit i<5*L := by
    apply (Nat.div_lt_iff_lt_mul (Ypos i)).mpr
    calc
      L*X i<L*(Y i*5) := Nat.mul_lt_mul_of_pos_left (rangeE i).2 hL
      _ = 5*L*Y i := by ac_rfl
  have lower i : L≤digit i := (Nat.le_div_iff_mul_le (Ypos i)).mpr
      (Nat.mul_le_mul_left L (rangeE i).1)
  have lowerBin i : digit i*Y i≤L*X i := Nat.div_mul_le_self ..
  have upperBin i : L*X i<(digit i+1)*Y i :=
      (Nat.div_lt_iff_lt_mul (Ypos i)).mp (by exact Nat.lt_succ_self _)
  obtain ⟨i,j,lt,de⟩ := repetition (5*L) digit upper
  obtain ⟨w,w_eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have wp : 0<w := by omega
  let u := h*w
  have UB : B<u := by
    have le := Nat.le_mul_of_pos_right h wp
    dsimp only [u,h] at *; omega
  have xfact : X j=X i*3^u := by
    dsimp [X,u]; rw [w_eq,Nat.mul_add,Nat.pow_add]
  have upow : 5^(B+1) ≤ 3^u := by
    have m := Nat.le_mul_of_pos_right h wp
    calc
      5^(B+1) ≤ 9^(B+1) := Nat.pow_le_pow_left (by decide) _
      _ = 3^h := (Nat.pow_mul 3 2 (B+1)).symm
      _ ≤ 3^u := Nat.pow_le_pow_right (by decide) m
  have ej : e i+(B+1)≤e j := by
    have base : 5^(e i+(B+1))≤X j := by
      rw [Nat.pow_add,xfact]
      exact Nat.mul_le_mul (rangeE i).1 upow
    have T : 5^(e i+(B+1))<5^(e j+1) :=
      Nat.lt_of_le_of_lt base ((Classical.choose_spec (bracket (Xpos j))).2)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).mp T)
  obtain ⟨v,ef⟩ := Nat.exists_eq_add_of_le (by omega : e i≤e j)
  have yfact : Y j=Y i*5^v := by dsimp [Y]; rw [ef,Nat.pow_add]
  have lo_i := lowerBin i
  have lo_j := lowerBin j
  rw [← de] at lo_j
  have up_i := upperBin i
  have up_j := upperBin j
  rw [← de] at up_j
  have rji := same_bin hL (lower i) (Ypos j) (Ypos i) (Xpos i) up_j lo_i
  have rij := same_bin hL (lower i) (Ypos i) (Ypos j) (Xpos j) up_i lo_j
  rw [xfact,yfact] at rji rij
  refine ⟨u,v,UB,by omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=X i*Y i)
    calc
      X i*Y i*(L*3^u) = L*(X i*3^u*Y i) := by ac_rfl
      _ < (L+1)*(X i*(Y i*5^v)) := rji
      _ = X i*Y i*((L+1)*5^v) := by ac_rfl
  · apply Nat.lt_of_mul_lt_mul_left (a:=X i*Y i)
    calc
      X i*Y i*(L*5^v) = L*(X i*(Y i*5^v)) := by ac_rfl
      _ < (L+1)*(X i*3^u*Y i) := rij
      _ = X i*Y i*((L+1)*3^u) := by ac_rfl

#print axioms near_unity
end SunMultiplicative
