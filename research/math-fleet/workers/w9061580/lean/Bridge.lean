import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

namespace OMA.E107FiniteBridge

abbrev Point := Fin 15
abbrev Coloring := Point → Point → Point → Bool
abbrev Flags := Point → Point → Bool

def PacketTriple (x y z : Bool) : Prop :=
  (x = true ∨ y = false ∨ z = true) ∧ (x = false ∨ y = true ∨ z = false)

structure Constraints (h : Coloring) (u : Flags) : Prop where
  quad {a b c d : Point} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    PacketTriple (h a b c) (h a b d) (h a c d) ∧
    PacketTriple (h a b c) (h a b d) (h b c d) ∧
    PacketTriple (h a b c) (h a c d) (h b c d) ∧
    PacketTriple (h a b d) (h a c d) (h b c d) ∧
    (h a b c = false ∨ h b c d = false ∨ u a d = true) ∧
    (h a b c = true ∨ h b c d = true ∨ u a d = false)
  quint {a b c d e : Point} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    (h a b c = true ∨ h b c d = true ∨ h c d e = true) ∧
    (h a b c = false ∨ h b c d = false ∨ h c d e = false)

private theorem packet_cases (x y z t : Bool) :
    ((x = y ∧ y = z) ∨ (x = y ∧ z = t) ∨ (y = z ∧ z = t)) →
    PacketTriple x y z ∧ PacketTriple x y t ∧ PacketTriple x z t ∧ PacketTriple y z t := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp [PacketTriple]

private def Chain (h : Coloring) (s : Bool) (n : Nat) (a : Point) (p : Point × Point) :=
  ∃ f : Nat → Point, f 0 = a ∧ f (n - 2) = p.1 ∧ f (n - 1) = p.2 ∧
    (∀ i, i + 1 < n → f i < f (i + 1)) ∧
    ∀ i, i + 2 < n → h (f i) (f (i + 1)) (f (i + 2)) = s

private theorem chain_four {h : Coloring} {s : Bool} {a b c d : Point}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h₁ : h a b c = s) (h₂ : h b c d = s) : Chain h s 4 a (c, d) := by
  refine ⟨(fun | 0 => a | 1 => b | 2 => c | _ => d), rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact hab
    | 1 => exact hbc
    | 2 => exact hcd
    | i + 3 => omega
  · intro i hi
    match i with
    | 0 => exact h₁
    | 1 => exact h₂
    | i + 2 => omega

private theorem chain_five {h : Coloring} {s : Bool} {a b c d e : Point}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h₁ : h a b c = s) (h₂ : h b c d = s) (h₃ : h c d e = s) : Chain h s 5 a (d, e) := by
  refine ⟨(fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => e), rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => exact hab
    | 1 => exact hbc
    | 2 => exact hcd
    | 3 => exact hde
    | i + 4 => omega
  · intro i hi
    match i with
    | 0 => exact h₁
    | 1 => exact h₂
    | 2 => exact h₃
    | i + 3 => omega

private theorem flag_clauses (x y u : Bool)
    (hp : x = true → y = true → u = true)
    (hn : x = false → y = false → u = false) :
    (x = false ∨ y = false ∨ u = true) ∧ (x = true ∨ y = true ∨ u = false) := by
  cases x <;> cases y <;> cases u <;> simp_all

private theorem chain_clauses (x y z : Bool)
    (hn : x = false → y = false → z = false → False)
    (hp : x = true → y = true → z = true → False) :
    (x = true ∨ y = true ∨ z = true) ∧ (x = false ∨ y = false ∨ z = false) := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem target_of_unsat (refute : ∀ (h : Coloring) (u : Flags), Constraints h u → False) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  change ∀ h : Coloring,
    (∀ a b c d : Point, a < b → b < c → c < d →
      (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) →
    (¬ ∃ a p, Chain h true 5 a p) →
    (∀ a p q, Chain h true 4 a p → Chain h false 4 a q → p.2 ≠ q.2) →
    ∃ a p, Chain h false 5 a p
  intro h hk noPos separate
  apply Classical.byContradiction
  intro noNeg
  let u : Flags := fun a d => decide (∃ c : Point, Chain h true 4 a (c, d))
  apply refute h u
  constructor
  · intro a b c d hab hbc hcd
    obtain ⟨p₁, p₂, p₃, p₄⟩ := packet_cases _ _ _ _ (hk a b c d hab hbc hcd)
    refine ⟨p₁, p₂, p₃, p₄, ?_⟩
    apply flag_clauses
    · intro t₁ t₂
      have yes : ∃ c' : Point, Chain h true 4 a (c', d) :=
        ⟨c, chain_four hab hbc hcd t₁ t₂⟩
      simp [u, yes]
    · intro t₁ t₂
      have no : ¬ ∃ c' : Point, Chain h true 4 a (c', d) := by
        intro witness
        obtain ⟨c', positive⟩ := witness
        exact separate a (c', d) (c, d) positive (chain_four hab hbc hcd t₁ t₂) rfl
      simp [u, no]
  · intro a b c d e hab hbc hcd hde
    apply chain_clauses
    · intro t₁ t₂ t₃
      exact noNeg ⟨a, (d, e), chain_five hab hbc hcd hde t₁ t₂ t₃⟩
    · intro t₁ t₂ t₃
      exact noPos ⟨a, (d, e), chain_five hab hbc hcd hde t₁ t₂ t₃⟩

private theorem packet_complement (x y z : Bool) :
    PacketTriple x y z → PacketTriple (!x) (!y) (!z) := by
  cases x <;> cases y <;> cases z <;> simp [PacketTriple]

private theorem flag_complement (x y u : Bool) :
    ((x = false ∨ y = false ∨ u = true) ∧ (x = true ∨ y = true ∨ u = false)) →
    (((!x) = false ∨ (!y) = false ∨ (!u) = true) ∧ ((!x) = true ∨ (!y) = true ∨ (!u) = false)) := by
  cases x <;> cases y <;> cases u <;> decide

private theorem quint_complement (x y z : Bool) :
    ((x = true ∨ y = true ∨ z = true) ∧ (x = false ∨ y = false ∨ z = false)) →
    (((!x) = true ∨ (!y) = true ∨ (!z) = true) ∧ ((!x) = false ∨ (!y) = false ∨ (!z) = false)) := by
  cases x <;> cases y <;> cases z <;> decide

theorem Constraints.complement {h : Coloring} {u : Flags} (H : Constraints h u) :
    Constraints (fun a b c => !(h a b c)) (fun a d => !(u a d)) := by
  constructor
  · intro a b c d hab hbc hcd
    obtain ⟨p₁, p₂, p₃, p₄, endpoint⟩ := H.quad hab hbc hcd
    exact ⟨packet_complement _ _ _ p₁, packet_complement _ _ _ p₂,
      packet_complement _ _ _ p₃, packet_complement _ _ _ p₄, flag_complement _ _ _ endpoint⟩
  · intro a b c d e hab hbc hcd hde
    exact quint_complement _ _ _ (H.quint hab hbc hcd hde)

theorem target_of_normalized_unsat
    (refute : ∀ (h : Coloring) (u : Flags), Constraints h u → h 0 1 2 = true → False) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  apply target_of_unsat
  intro h u H
  cases e : h 0 1 2 with
  | true => exact refute h u H e
  | false => exact refute _ _ H.complement (by simp [e])

end OMA.E107FiniteBridge
