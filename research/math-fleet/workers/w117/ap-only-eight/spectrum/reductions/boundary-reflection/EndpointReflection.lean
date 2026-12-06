import OriginalBridge

/- Conditional reversal of the endpoint-extended 279-point board. -/

namespace W117EndpointReflection

open Green17Bridge

abbrev Clause := List (Nat × Bool)

def Rows : List Clause :=
  apClauses 2 false ++ (apClauses 16 true ++
  (pairClauses ++ [[(277, false)], [(276, false)], witnessClause]))

def Holds (f : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, f l.1 = l.2

private theorem rows_iff (f : Nat → Bool) :
    counterexampleCNF.eval f = true ↔ ∀ c ∈ Rows, Holds f c := by
  change Rows.toArray.all (fun c => c.any (fun l => f l.1 == l.2)) = true ↔ _
  simp [Holds, Array.all_eq_true, List.any_eq_true]

def AP (f : Nat → Bool) (n m : Nat) (pol : Bool) : Prop :=
  ∀ a d, 0 < d → a + m*d < n → ∃ t, t ≤ m ∧ f (a+t*d) = pol

private theorem holds_ap (f : Nat → Bool) (m : Nat) (p : Bool) (a d : Nat) :
    Holds f (apClause m p a d) ↔ ∃ t, t ≤ m ∧ f (a+t*d) = p := by
  constructor
  · rintro ⟨l, hl, val⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    exact ⟨t, by have := List.mem_range.mp ht; omega, val⟩
  · rintro ⟨t, ht, val⟩
    exact ⟨(a+t*d,p), List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩, val⟩

private theorem family (f : Nat → Bool) {m : Nat} (hm : 0 < m) (p : Bool) :
    (∀ c ∈ apClauses m p, Holds f c) ↔ AP f 278 m p := by
  constructor
  · intro h a d hd fit
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    change a + m * (j + 1) < 278 at fit
    apply (holds_ap f m p a (j+1)).mp
    apply h
    apply List.mem_flatMap.mpr
    have hprod : (j+1)*m ≤ 277 := by simpa [Nat.mul_comm] using (show m*(j+1) ≤ 277 by omega)
    have hj : j+1 ≤ 277/m := (Nat.le_div_iff_mul_le hm).mpr hprod
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩
  · intro h c hc
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    have := List.mem_range.mp ha
    exact (holds_ap f m p a (j+1)).mpr (h a (j+1) (by omega) (by omega))

structure Packet (f : Nat → Bool) : Prop where
  red3 : AP f 278 2 false
  blue17 : AP f 278 16 true
  endpoint : ∀ d, 0 < d → d ≤ 139 → f (278-2*d) = false ∨ f (278-d) = false
  last : f 277 = false
  previous : f 276 = false

private theorem pairs (f : Nat → Bool) :
    (∀ c ∈ pairClauses, Holds f c) ↔
    ∀ d, 0 < d → d ≤ 139 → f (278-2*d) = false ∨ f (278-d) = false := by
  constructor
  · intro h d hd bound
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    have hc : pairClause (j+1) ∈ pairClauses :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
    simpa [Holds, pairClause] using h _ hc
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    have := List.mem_range.mp hj
    simpa [Holds, pairClause] using h (j+1) (by omega) (by omega)

private theorem last_witness {f : Nat → Bool} (h : Packet f) : Holds f witnessClause := by
  obtain ⟨t, ht, red⟩ := h.blue17 261 1 (by decide) (by decide)
  simp only [Nat.mul_one] at red
  have small : t < 15 := by
    by_contra! high
    have cases : t = 15 ∨ t = 16 := by omega
    rcases cases with rfl | rfl
    · simp [h.previous] at red
    · simp [h.last] at red
  exact ⟨(261+t,true), List.mem_map.mpr ⟨t, List.mem_range.mpr small, rfl⟩, red⟩

theorem packet_iff (f : Nat → Bool) : counterexampleCNF.eval f = true ↔ Packet f := by
  rw [rows_iff]
  constructor
  · intro h
    refine ⟨(family f (by decide : 0 < 2) false).mp ?_,
      (family f (by decide : 0 < 16) true).mp ?_,
      (pairs f).mp ?_, ?_, ?_⟩
    · intro c hc; exact h c (by simp [Rows, hc])
    · intro c hc; exact h c (by simp [Rows, hc])
    · intro c hc; exact h c (by simp [Rows, hc])
    · simpa [Holds] using h [(277,false)] (by simp [Rows])
    · simpa [Holds] using h [(276,false)] (by simp [Rows])
  · intro h c hc
    simp only [Rows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc | rfl | rfl | rfl
    · exact (family f (m := 2) (by decide) false).mpr h.red3 _ hc
    · exact (family f (m := 16) (by decide) true).mpr h.blue17 _ hc
    · exact (pairs f).mpr h.endpoint _ hc
    · simpa [Holds] using h.last
    · simpa [Holds] using h.previous
    · exact last_witness h

def extended (f : Nat → Bool) (x : Nat) : Bool := if x=278 then true else f x

def reversed (f : Nat → Bool) (x : Nat) : Bool := extended f (278-x)

private theorem extend_red {f : Nat → Bool} (h : Packet f) : AP (extended f) 279 2 false := by
  intro a d hd fit
  by_cases inside : a+2*d < 278
  · obtain ⟨t, ht, val⟩ := h.red3 a d hd inside
    have bound := Nat.mul_le_mul_right d ht
    exact ⟨t, ht, by simpa [extended, show a+t*d ≠ 278 by omega] using val⟩
  · have endp : a+2*d = 278 := by omega
    rcases h.endpoint d hd (by omega) with v | v
    · refine ⟨0, by decide, ?_⟩
      simpa [extended, show a ≠ 278 by omega, show 278-2*d = a by omega] using v
    · refine ⟨1, by decide, ?_⟩
      simpa [extended, show a+d ≠ 278 by omega, show 278-d = a+d by omega] using v

private theorem extend_blue {f : Nat → Bool} (h : Packet f) : AP (extended f) 279 16 true := by
  intro a d hd fit
  by_cases inside : a+16*d < 278
  · obtain ⟨t, ht, val⟩ := h.blue17 a d hd inside
    have bound := Nat.mul_le_mul_right d ht
    exact ⟨t, ht, by simpa [extended, show a+t*d ≠ 278 by omega] using val⟩
  · exact ⟨16, by decide, by simp [extended, show a+16*d = 278 by omega]⟩

private theorem reverse_ap {u : Nat → Bool} {m : Nat} {p : Bool} (h : AP u 279 m p) :
    AP (fun x => u (278-x)) 279 m p := by
  intro a d hd fit
  let b := 278-(a+m*d)
  have bd : b+m*d < 279 := by dsimp [b]; omega
  obtain ⟨i, hi, col⟩ := h b d hd bd
  have ile := Nat.mul_le_mul_right d hi
  refine ⟨m-i, by omega, ?_⟩
  change u (278-(a+(m-i)*d)) = p
  have index : 278-(a+(m-i)*d) = b+i*d := by
    rw [Nat.sub_mul]
    dsimp [b]
    omega
  simpa only [index] using col

private theorem restrict_ap {u : Nat → Bool} {m : Nat} {p : Bool} (h : AP u 279 m p) :
    AP u 278 m p := by
  intro a d hd fit
  exact h a d hd (by omega)

theorem preserves (f : Nat → Bool) (model : counterexampleCNF.eval f = true)
    (first : f 0 = true) (second : f 1 = false) (third : f 2 = false) :
    counterexampleCNF.eval (reversed f) = true := by
  have packet := (packet_iff f).mp model
  have r : AP (reversed f) 279 2 false := reverse_ap (extend_red packet)
  have b : AP (reversed f) 279 16 true := reverse_ap (extend_blue packet)
  apply (packet_iff _).mpr
  refine ⟨restrict_ap r, restrict_ap b, ?_, ?_, ?_⟩
  · intro d hd bound
    obtain ⟨t, ht, v⟩ := r (278-2*d) d hd (by omega)
    have cases : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact Or.inl (by simpa using v)
    · exact Or.inr (by simpa [show 278-2*d+d = 278-d by omega] using v)
    · have at_end : 278-2*d+2*d = 278 := by omega
      simp [at_end, reversed, extended, first] at v
  · simpa [reversed, extended] using second
  · simpa [reversed, extended] using third

theorem boundary_of_model (f : Nat → Bool) (model : counterexampleCNF.eval f = true) :
    reversed f 0 = true ∧ reversed f 1 = false ∧ reversed f 2 = false := by
  have h := (packet_iff f).mp model
  simp [reversed, extended, h.last, h.previous]

theorem involutive_on (f : Nat → Bool) (first : f 0 = true) (i : Nat) (bound : i < 278) :
    reversed (reversed f) i = f i := by
  by_cases zero : i = 0
  · subst i; simp [reversed, extended, first]
  · have hi : 278-i ≠ 278 := by omega
    have same : 278-(278-i) = i := by omega
    simp [reversed, extended, hi, same, show i ≠ 278 by omega]

end W117EndpointReflection
#print axioms W117EndpointReflection.packet_iff
#print axioms W117EndpointReflection.preserves
