module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Omega
import Init.ByCases
import Init.RCases
@[expose] public section

namespace SunA154258.ConsecutiveShifts.PrefixShell

private theorem first {P : Nat → Prop} (ex : ∃ i, P i) :
    ∃ j, P j ∧ ∀ i, P i → j ≤ i := by
  have aux (n : Nat) : (∃ i ≤ n, P i) → ∃ j, P j ∧ ∀ i, P i → j ≤ i := by
    induction n with
    | zero =>
      rintro ⟨i,hi,h⟩
      exact ⟨i,h,by intro a _; omega⟩
    | succ n ih =>
      intro h
      by_cases earlier : ∃ i ≤ n, P i
      · exact ih earlier
      · obtain ⟨j,hj,hp⟩ := h
        refine ⟨j,hp,?_⟩
        intro i hi
        by_cases e : j ≤ i
        · exact e
        · exact False.elim (earlier ⟨i,by omega,hi⟩)
  obtain ⟨i,hi⟩ := ex
  exact aux i ⟨i,Nat.le_refl _,hi⟩

/-- Cover all indices satisfying P whenever no such index can be k steps past the first. -/
theorem finite_band (f : Nat → Nat) (P : Nat → Prop) (k : Nat)
    (gap : ∀ i j, P i → P j → i+k ≤ j → False) :
    ∃ xs : List Nat, xs.length ≤ k ∧ ∀ i, P i → f i ∈ xs := by
  by_cases ex : ∃ i, P i
  · obtain ⟨lo,hlo,small⟩ := first ex
    refine ⟨(List.range k).map (fun j => f (lo+j)),by simp,?_⟩
    intro i hi
    have low := small i hi
    have upper : ¬lo+k ≤ i := gap lo i hlo hi
    exact List.mem_map.mpr ⟨i-lo,List.mem_range.mpr (by omega),congrArg f (by omega)⟩
  · exact ⟨[],by simp,fun i hi => False.elim (ex ⟨i,hi⟩)⟩

theorem center_band {f : Nat → Nat} (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (r y : Nat) (grow : ∀ i, 4*f i ≤ f (i+r)) :
    ∃ xs : List Nat, xs.length ≤ r ∧ ∀ i, y ≤ 2*f i ∧ f i < 2*y → f i ∈ xs := by
  apply finite_band
  intro i j hi hj hij
  have h1 := grow i
  have h2 := mono _ _ hij
  omega

theorem companion_band {f : Nat → Nat} (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (convex : ∀ i k, f i + f k ≤ f (i+k) + 1)
    (c y h b : Nat) (large : h < f b) :
    ∃ xs : List Nat, xs.length ≤ b ∧ ∀ i, y ≤ c+f i ∧ c+f i < y+h → c+f i ∈ xs := by
  apply finite_band
  intro i j hi hj hij
  have h1 := convex i b
  have h2 := mono _ _ hij
  omega

private theorem collect {b y h : Nat} {f : Nat → Nat} (rows : ∀ c, ∃ xs : List Nat, xs.length ≤ b ∧
      ∀ i, y ≤ c+f i ∧ c+f i < y+h → c+f i ∈ xs) (cs : List Nat) :
    ∃ xs : List Nat, xs.length ≤ cs.length*b ∧
      ∀ c ∈ cs, ∀ i, y ≤ c+f i ∧ c+f i < y+h → c+f i ∈ xs := by
  induction cs with
  | nil => exact ⟨[],by simp,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons c cs ih =>
    obtain ⟨xs,hx,hit⟩ := rows c
    obtain ⟨ys,hy,rest⟩ := ih
    refine ⟨xs++ys,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro a ha i hwin
      rcases List.mem_cons.mp ha with rfl | hin
      · exact List.mem_append_left _ (hit i hwin)
      · exact List.mem_append_right _ (rest a hin i hwin)

/-- Count distinct sums in a window separated from the origin, including any subset of the sums. -/
theorem shell {f g : Nat → Nat} (fm : ∀ i j, i ≤ j → f i ≤ f j)
    (gm : ∀ i j, i ≤ j → g i ≤ g j)
    (fc : ∀ i k, f i + f k ≤ f (i+k)+1) (gc : ∀ i k, g i + g k ≤ g (i+k)+1)
    (fr gr b t y h : Nat) (fg : ∀ i, 4*f i ≤ f (i+fr)) (gg : ∀ i, 4*g i ≤ g (i+gr))
    (lb : h < f b) (lt : h < g t) (far : h ≤ y)
    (xs : List Nat) (nd : xs.Nodup)
    (hit : ∀ x ∈ xs, y ≤ x ∧ x < y+h ∧ ∃ i j, x=f i+g j) :
    xs.length ≤ fr*t + gr*b := by
  obtain ⟨cs,hc,coverf⟩ := center_band fm fr y fg
  obtain ⟨ds,hd,coverg⟩ := center_band gm gr y gg
  obtain ⟨as,ha,r1⟩ := collect (fun c => companion_band gm gc c y h t lt) cs
  obtain ⟨bs,hb,r2⟩ := collect (fun c => companion_band fm fc c y h b lb) ds
  have sub : xs ⊆ as++bs := by
    intro x hx
    obtain ⟨lo,hi,i,j,eq⟩ := hit x hx
    by_cases p : y ≤ 2*f i
    · have mc := coverf i ⟨p,by omega⟩
      exact eq ▸ List.mem_append_left _ (r1 (f i) mc j ⟨by omega,by omega⟩)
    · have mc := coverg j ⟨by omega,by omega⟩
      have ex : x = g j + f i := by omega
      exact ex ▸ List.mem_append_right _ (r2 (g j) mc i ⟨by omega,by omega⟩)
  have l := nd.length_le_of_subset sub
  rw [List.length_append] at l
  have c := Nat.mul_le_mul_right t hc
  have d := Nat.mul_le_mul_right b hd
  omega

theorem extend_prefix (C : Nat → Nat)
    (short : ∀ a b, a ≤ 190 → C (b+a) ≤ C b+C a)
    (long : ∀ a b, 190 < a → a ≤ b → C (b+a)-C b < C a) (x h : Nat) :
    C (x+h) ≤ C x+C h := by
  have ordered (a b : Nat) (ab : a ≤ b) : C (b+a) ≤ C b+C a := by
    by_cases small : a ≤ 190
    · exact short a b small
    · have q := long a b (by omega) ab
      omega
  by_cases e : h ≤ x
  · exact ordered h x e
  · simpa only [Nat.add_comm h x,Nat.add_comm (C h) (C x)] using ordered x h (by omega)

#print axioms shell
#print axioms extend_prefix
end SunA154258.ConsecutiveShifts.PrefixShell
