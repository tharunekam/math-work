prelude
import Init.Omega
import Init.Data.List.Erase
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

/-! A constructive cubic-rank baseline for the infinite Sidon problem. -/

namespace Erdos39.InfiniteGreedy

/-- All values excluded when adjoining a new mark. -/
def forbidden (L : List Nat) : List Nat :=
  L ++ (L.flatMap fun a => L.map fun b => (a+b)/2) ++
    (L.flatMap fun a => L.flatMap fun b => L.map fun c => a+b-c)

private theorem length_flat_fixed {α β : Type} (L : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) : (L.flatMap f).length = L.length*k := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem forbidden_length (L : List Nat) :
    (forbidden L).length = L.length + L.length^2 + L.length^3 := by
  have h₂ := length_flat_fixed L (fun a => L.map fun b => (a+b)/2) L.length
    (fun _ => List.length_map _)
  have h₃ := length_flat_fixed L (fun a => L.flatMap fun b => L.map fun c => a+b-c)
    (L.length*L.length) (fun a => length_flat_fixed L _ L.length (fun _ => List.length_map _))
  simp only [forbidden, List.length_append, h₂, h₃, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
    Nat.mul_assoc]

/-- Scan from start, removing every encountered value before continuing. -/
def firstMissing : Nat → Nat → List Nat → Nat
  | 0, start, _ => start
  | fuel+1, start, L =>
    if start ∈ L then firstMissing fuel (start+1) (L.erase start) else start

private theorem firstMissing_spec (fuel start : Nat) (L : List Nat) (h : L.length ≤ fuel) :
    start ≤ firstMissing fuel start L ∧ firstMissing fuel start L ≤ start+fuel ∧
      firstMissing fuel start L ∉ L := by
  induction fuel generalizing start L with
  | zero =>
    cases L with
    | nil => simp [firstMissing]
    | cons a L => simp at h
  | succ fuel ih =>
    by_cases hm : start ∈ L
    · rw [firstMissing, if_pos hm]
      have hl := List.length_erase_of_mem hm
      obtain ⟨hlo, hhi, hout⟩ := ih (start+1) (L.erase start) (by omega)
      refine ⟨by omega, by omega, ?_⟩
      intro hin
      exact hout ((List.mem_erase_of_ne (by omega)).mpr hin)
    · simp [firstMissing, hm]

private theorem firstMissing_min (fuel start y : Nat) (L : List Nat)
    (hlo : start ≤ y) (hhi : y < firstMissing fuel start L) : y ∈ L := by
  induction fuel generalizing start L with
  | zero => change y < start at hhi; omega
  | succ fuel ih =>
    by_cases hm : start ∈ L
    · rw [firstMissing, if_pos hm] at hhi
      by_cases he : y=start
      · exact he ▸ hm
      · exact List.mem_of_mem_erase (ih (start+1) (L.erase start) (by omega) hhi)
    · rw [firstMissing, if_neg hm] at hhi
      omega

def newMark (L : List Nat) : Nat := firstMissing (forbidden L).length 1 (forbidden L)

theorem newMark_spec (L : List Nat) :
    0 < newMark L ∧ newMark L ≤ 1 + L.length + L.length^2 + L.length^3 ∧
      newMark L ∉ forbidden L := by
  obtain ⟨hlo, hhi, hout⟩ := firstMissing_spec (forbidden L).length 1 (forbidden L) (Nat.le_refl _)
  change 0 < firstMissing _ _ _ ∧ firstMissing _ _ _ ≤ _ ∧ firstMissing _ _ _ ∉ _
  refine ⟨hlo, Nat.le_trans hhi ?_, hout⟩
  rw [forbidden_length L]
  omega

private theorem old_forbidden {L : List Nat} {a : Nat} (ha : a ∈ L) : a ∈ forbidden L :=
  List.mem_append_left _ (List.mem_append_left _ ha)

private theorem half_forbidden {L : List Nat} {a b : Nat} (ha : a ∈ L) (hb : b ∈ L) :
    (a+b)/2 ∈ forbidden L :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap_of_mem ha
    (List.mem_map_of_mem hb)))

private theorem triple_forbidden {L : List Nat} {a b c : Nat}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) : a+b-c ∈ forbidden L :=
  List.mem_append_right _ (List.mem_flatMap_of_mem ha
    (List.mem_flatMap_of_mem hb (List.mem_map_of_mem hc)))

private theorem forbidden_mono (L : List Nat) (x v : Nat) (hv : v ∈ forbidden L) :
    v ∈ forbidden (x::L) := by
  simp only [forbidden, List.mem_append, List.mem_flatMap, List.mem_map] at hv
  rcases hv with (hold | ⟨a, ha, b, hb, he⟩) | ⟨a, ha, b, hb, c, hc, he⟩
  · exact old_forbidden (List.mem_cons_of_mem _ hold)
  · exact he ▸ half_forbidden (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
  · exact he ▸ triple_forbidden (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
      (List.mem_cons_of_mem _ hc)

/-- Unordered sum representations, including doubles, are unique. -/
def Sidon (P : Nat → Prop) : Prop :=
  ∀ a b c d, P a → P b → P c → P d → a+b = c+d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

theorem extend_sidon {L : List Nat} {x : Nat} (h : Sidon (fun a => a ∈ L))
    (fresh : x ∉ forbidden L) : Sidon (fun a => a ∈ x::L) := by
  have half (a b : Nat) (ha : a ∈ L) (hb : b ∈ L) (he : x+x = a+b) : False := by
    apply fresh
    have hx : x = (a+b)/2 := by omega
    rw [hx]
    exact half_forbidden ha hb
  have triple (a b c : Nat) (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
      (he : x+c = a+b) : False := by
    apply fresh
    have hx : x = a+b-c := by omega
    rw [hx]
    exact triple_forbidden ha hb hc
  intro a b c d ha hb hc hd he
  rcases List.mem_cons.mp ha with ha | ha <;>
    rcases List.mem_cons.mp hb with hb | hb <;>
    rcases List.mem_cons.mp hc with hc | hc <;>
    rcases List.mem_cons.mp hd with hd | hd
  all_goals first
    | exact h a b c d ha hb hc hd he
    | omega
    | exact False.elim (half a b ha hb (by omega))
    | exact False.elim (half c d hc hd (by omega))
    | exact False.elim (triple a b c ha hb hc (by omega))
    | exact False.elim (triple a b d ha hb hd (by omega))
    | exact False.elim (triple c d a hc hd ha (by omega))
    | exact False.elim (triple c d b hc hd hb (by omega))

def stage : Nat → List Nat
  | 0 => []
  | n+1 => newMark (stage n) :: stage n

def mark (n : Nat) : Nat := newMark (stage n)

theorem stage_length (n : Nat) : (stage n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stage, ih]

theorem stage_sidon (n : Nat) : Sidon (fun a => a ∈ stage n) := by
  induction n with
  | zero => intro _ _ _ _ h; contradiction
  | succ n ih => exact extend_sidon ih (newMark_spec _).2.2

theorem mark_mem {i n : Nat} (hi : i < n) : mark i ∈ stage n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · subst i; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem mark_fresh (n : Nat) : mark n ∉ stage n := fun hn =>
  (newMark_spec _).2.2 (old_forbidden hn)

theorem mark_injective {i j : Nat} (h : mark i = mark j) : i = j := by
  by_cases hij : i < j
  · exact False.elim (mark_fresh j (h ▸ mark_mem hij))
  · by_cases hji : j < i
    · exact False.elim (mark_fresh i (h.symm ▸ mark_mem hji))
    · omega

theorem mark_bounds (n : Nat) : 0 < mark n ∧ mark n ≤ 1+n+n^2+n^3 := by
  obtain ⟨hp, hb, _⟩ := newMark_spec (stage n)
  rw [stage_length] at hb
  exact ⟨hp, hb⟩

theorem mark_next (n : Nat) : mark n < mark (n+1) := by
  have fresh := (newMark_spec (stage (n+1))).2.2
  have hp := (mark_bounds (n+1)).1
  by_cases he : mark (n+1) = mark n
  · exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self n)) (mark_injective he).symm)
  · by_cases hlt : mark (n+1) < mark n
    · have old := firstMissing_min (forbidden (stage n)).length 1 (mark (n+1))
          (forbidden (stage n)) hp hlt
      exact False.elim (fresh (forbidden_mono (stage n) (mark n) _ old))
    · omega

theorem mark_increasing {i j : Nat} (h : i < j) : mark i < mark j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i; exact mark_next _
    · exact Nat.lt_trans (ih (by omega)) (mark_next _)

theorem range_sidon : Sidon (fun a => ∃ n, mark n = a) := by
  intro a b c d ha hb hc hd he
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk⟩ := hc
  obtain ⟨l, hl⟩ := hd
  subst a
  subst b
  subst c
  subst d
  exact stage_sidon (i+j+k+l+1) _ _ _ _ (mark_mem (by omega)) (mark_mem (by omega))
    (mark_mem (by omega)) (mark_mem (by omega)) he

/-- A single infinite positive Sidon sequence with an explicit cubic rank bound. -/
theorem infinite_sidon_cubic :
    ∃ f : Nat → Nat, (∀ i j, f i = f j → i=j) ∧
      (∀ i j, i<j → f i < f j) ∧ Sidon (fun a => ∃ n, f n = a) ∧
      (∀ n, 0 < f n ∧ f n ≤ 1+n+n^2+n^3) :=
  ⟨mark, fun _ _ h => mark_injective h, fun _ _ h => mark_increasing h, range_sidon, mark_bounds⟩

/-- The first k distinct marks all lie in the interval [1,k³]. -/
theorem first_marks_below_cube {i k : Nat} (hi : i < k) : mark i ≤ k^3 := by
  have hpoly : 1+i+i^2+i^3 ≤ (i+1)^3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add,
      Nat.mul_one, Nat.one_mul]
    omega
  exact Nat.le_trans (mark_bounds i).2 (Nat.le_trans hpoly (Nat.pow_le_pow_left hi 3))

/-- At each cubic cutoff k³, Fin k indexes distinct positive elements of the same Sidon set. -/
theorem cubic_cutoff (k : Nat) :
    ∃ f : Fin k → Nat, (∀ i j, f i = f j → i=j) ∧
      ∀ i, (∃ n, mark n = f i) ∧ 0 < f i ∧ f i ≤ k^3 :=
  ⟨fun i => mark i.val, fun _ _ h => Fin.ext (mark_injective h),
    fun i => ⟨⟨i.val, rfl⟩, (mark_bounds _).1, first_marks_below_cube i.isLt⟩⟩

end Erdos39.InfiniteGreedy
