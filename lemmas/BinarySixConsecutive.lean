import Init

/-! Exact maximum length of a run of odd integers covered by the six
certified binary half-exponent divisors. -/

namespace BinarySixConsecutive

/-- The known divisors excluded from an odd binary half-exponent. -/
def divisors : List Nat := [67, 139, 193, 373, 409, 499]

/-- Product of the six pairwise relatively prime divisors. -/
def period : Nat := 136829455081687

/-- An odd CRT solution whose six consecutive odd terms use successive divisors. -/
def start : Nat := 234838635587299

private theorem small (v : Fin 6) : v.val < divisors.length := v.isLt
private theorem table : ∀ v : Fin 6, divisors[v.val]'(small v) ∣ start + 2*v.val ∧
    divisors[v.val]'(small v) ∣ 2*period := by decide

/-- The concrete progression excludes all six terms for every translate. -/
theorem six_covered (k i : Nat) (hi : i < 6) :
    ∃ d ∈ divisors, d ∣ (start + 2 * period * k + 2*i) := by
  let j : Fin 6 := ⟨i, hi⟩
  obtain ⟨base,step⟩ := table j
  refine ⟨divisors[j.val],List.getElem_mem (small j), ?_⟩
  have h := Nat.dvd_add base (Nat.dvd_mul_right_of_dvd step k)
  rw [Nat.add_right_comm start (2*period*k) (2*i)]
  exact h

private theorem hit_unique {a d : Nat} (big : 12 < d) {i j : Fin 7}
    (one : d ∣ a + 2*i.val) (two : d ∣ a + 2*j.val) : i = j := by
  obtain ⟨u, hu⟩ := one
  obtain ⟨v, hv⟩ := two
  have le (c b : Nat) (h : c < b) : d*c + d ≤ d*b := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left d h
  have same : u = v := by
    by_cases h : u < v
    · have := le u v h
      omega
    · by_cases g : v < u
      · have := le v u g
        omega
      · omega
  apply Fin.ext
  rw [same] at hu
  omega

/-- Seven consecutive odd terms always include one integer missed by all six divisors. -/
theorem seven_has_survivor (a : Nat) :
    ∃ i : Fin 7, ∀ d ∈ divisors, ¬ d ∣ a + 2*i.val := by
  classical
  apply Classical.byContradiction
  intro fail
  have allHit (i : Fin 7) : ∃ d ∈ divisors, d ∣ a + 2*i.val := by
    apply Classical.byContradiction
    intro miss
    exact fail ⟨i, fun d hd h => miss ⟨d,hd,h⟩⟩
  let pick := fun i : Fin 7 => (allHit i).choose
  have valid (i : Fin 7) : pick i ∈ divisors ∧ pick i ∣ a+2*i.val :=
    (allHit i).choose_spec
  have sizes : ∀ d ∈ divisors, 12 < d := by
    intro d hd
    simp only [divisors,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have inj {i j : Fin 7} (h : pick i = pick j) : i = j :=
    hit_unique (sizes _ (valid i).1) (valid i).2 (h ▸ (valid j).2)
  let indices : List (Fin 7) := [0,1,2,3,4,5,6]
  have nd : indices.Nodup := by decide
  have nd' : (indices.map pick).Nodup :=
    List.Pairwise.map pick (fun _ _ h e => h (inj e)) nd
  have sub : indices.map pick ⊆ divisors := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    exact (valid i).1
  have impossible := nd'.length_le_of_subset sub
  simp [indices, divisors] at impossible

end BinarySixConsecutive
