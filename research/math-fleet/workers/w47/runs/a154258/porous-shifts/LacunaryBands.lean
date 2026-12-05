module

prelude
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Lemmas
public import Init.Data.Nat.MinMax
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Pow
public import Init.Omega
import Init.ByCases
import Init.RCases

@[expose] public section
namespace A154258.Porosity

structure Doubles (f : Nat → Nat) : Prop where
  mono : ∀ {i j}, i ≤ j → f i ≤ f j
  grow : ∀ i, 2*f i ≤ f (i+2)

theorem grow_iter {f : Nat → Nat} (h : Doubles f) (i k : Nat) :
    2^k*f i ≤ f (i+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih)
      (by simpa only [Nat.mul_succ,Nat.add_assoc] using h.grow (i+2*k))

private theorem least_witness {P : Nat → Prop} (ex : ∃ i, P i) :
    ∃ j, P j ∧ ∀ i < j, ¬ P i := by
  have aux (n : Nat) : (∃ i ≤ n, P i) → ∃ j, P j ∧ ∀ i < j, ¬ P i := by
    induction n with
    | zero =>
      rintro ⟨i,hi,hP⟩
      exact ⟨i,hP,fun j hj _ => by omega⟩
    | succ n ih =>
      intro h
      by_cases earlier : ∃ i ≤ n, P i
      · exact ih earlier
      · obtain ⟨j,hj,hP⟩ := h
        exact ⟨j,hP,fun i hi hiP => earlier ⟨i,by omega,hiP⟩⟩
  obtain ⟨i,hi⟩ := ex
  exact aux i ⟨i,Nat.le_refl _,hi⟩

/-- A sequence doubling every two indices visits [T,2^k T] at no more
than 2(k+1) distinct indices. The returned list covers their values. -/
theorem dyadic_values {f : Nat → Nat} (h : Doubles f) (T k : Nat) (hT : 0 < T) :
    ∃ xs : List Nat, xs.length ≤ 2*(k+1) ∧
      ∀ i, T ≤ f i → f i ≤ 2^k*T → f i ∈ xs := by
  by_cases ex : ∃ i, T ≤ f i
  · obtain ⟨j,hj,least⟩ := least_witness ex
    let xs := (List.range (2*(k+1))).map fun a => f (j+a)
    refine ⟨xs,by simp [xs],?_⟩
    intro i hlo hhi
    have hji : j ≤ i := by
      by_cases hle : j ≤ i
      · exact hle
      · exact False.elim (least i (by omega) hlo)
    have hmax : i < j+2*(k+1) := by
      by_cases hi : i < j+2*(k+1)
      · exact hi
      · have hcross := Nat.le_trans (grow_iter h j (k+1)) (h.mono (Nat.le_of_not_gt hi))
        have hstep : 2^k*T < 2^(k+1)*T :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)) hT
        have hmore := Nat.mul_le_mul_left (2^(k+1)) hj
        omega
    exact List.mem_map.mpr ⟨i-j,List.mem_range.mpr (by omega),congrArg f (by omega)⟩
  · exact ⟨[],by simp,fun i hi _ => False.elim (ex ⟨i,hi⟩)⟩

/-- Within a window of width H, a translate of a two-step doubling sequence
is covered by at most 31 bands of width W whenever H ≤ 8192W. -/
theorem translated_bands {f : Nat → Nat} (h : Doubles f) (C Y H W : Nat)
    (hW : 0 < W) (width : H ≤ 8192*W) :
    ∃ bands : List Nat, bands.length ≤ 31 ∧ ∀ i,
      Y ≤ C+f i → C+f i ≤ Y+H →
      ∃ b ∈ bands, b ≤ C+f i ∧ C+f i ≤ b+W := by
  let T := max W (Y-C)
  have hWT : W ≤ T := Nat.le_max_left _ _
  have hYT : Y-C ≤ T := Nat.le_max_right _ _
  obtain ⟨xs,hxs,hcover⟩ := dyadic_values h T 14 (Nat.lt_of_lt_of_le hW hWT)
  refine ⟨C :: xs.map (fun x => C+x),by simp only [List.length_cons,List.length_map]; omega,?_⟩
  intro i hlo hhi
  by_cases small : f i ≤ W
  · exact ⟨C,List.mem_cons_self ..,by omega,by omega⟩
  · have hlow : T ≤ f i := by dsimp [T]; omega
    have hmul := Nat.mul_le_mul_left 8192 hWT
    have hhigh : f i ≤ 2^14*T := by change f i ≤ 16384*T; omega
    have hin := hcover i hlow hhigh
    exact ⟨C+f i,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f i,hin,rfl⟩),
      Nat.le_refl _,Nat.le_add_right _ _⟩

end A154258.Porosity

#print axioms A154258.Porosity.grow_iter
#print axioms A154258.Porosity.dyadic_values
#print axioms A154258.Porosity.translated_bands
