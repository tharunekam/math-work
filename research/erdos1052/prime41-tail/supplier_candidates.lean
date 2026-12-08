import Init

namespace Supplier8191

def anchors (j : Fin 8) : Nat :=
  #[1, 1303, 3301, 3361, 4301203, 4379383, 11094661, 14456343283][j.val]?.getD 0

def child (i : Fin 5) : Nat := #[8191, 262111, 524221, 1048447, 2096893][i.val]?.getD 0
def keys : List Nat := [2, 4, 8, 16, 32, 64, 82, 128, 164, 256, 328, 512, 656, 1024, 1312, 2048, 2606, 2624, 3362, 4096, 5212, 5248, 6602, 6722, 6724, 8192, 10424, 10496, 13204, 13444, 13448, 16384, 20848, 20992, 26408, 26888, 26896, 32768]

def candidates (i : Fin 5) : List Nat :=
  match i.val with
  | 0 => [262111, 1048447, 27538141]
  | 1 => [524221]
  | 2 => [1375555903, 1762431001, 14095254247]
  | 3 => [2096893, 3524878813, 7047660733, 8588877823, 11004499711]
  | 4 => [343890451]
  | _ => []

private def witnessRow (i : Fin 5) : List Nat :=
  match i.val with
  | 0 => [0, 3, 7, 3, 0, 3, 3, 0, 17, 3, 3, 7, 5, 3, 3, 1531, 5, 397, 0, 3, 3, 3, 7, 13, 3, 11, 7, 5, 3, 3, 7, 3, 3, 3, 11, 7, 3, 7]
  | 1 => [0, 3, 13, 3, 137, 3, 3, 761, 13, 3, 3, 41, 5, 3, 3, 5197, 5, 5347, 13, 3, 3, 3, 349, 17, 3, 71, 29, 5, 3, 3, 67, 3, 3, 3, 17, 11, 3, 13]
  | 2 => [17, 3, 41, 3, 1447, 3, 3, 29, 7, 3, 3, 17, 5, 3, 3, 43, 5, 0, 0, 3, 3, 3, 61, 2243, 3, 37, 103, 5, 3, 3, 179, 3, 3, 3, 109, 0, 3, 73]
  | 3 => [0, 3, 5, 3, 29, 3, 3, 5, 19, 3, 3, 7, 59, 3, 3, 5, 103, 127, 0, 3, 3, 3, 7, 0, 3, 0, 7, 0, 3, 3, 5, 3, 3, 3, 5, 5, 3, 5]
  | 4 => [5, 3, 7, 3, 5, 3, 3, 13, 0, 3, 3, 5, 103, 3, 3, 21407, 4523, 13, 5, 3, 3, 3, 5, 5, 3, 5, 7, 73, 3, 3, 7, 3, 3, 3, 11, 7, 3, 7]
  | _ => []

private theorem anchor_pos : ∀ j : Fin 8, 0 < anchors j := by decide +kernel
private theorem tableKeys : ∀ (j : Fin 8) (b : Fin 16) (c : Fin 3),
    (1 ≤ b.val ∧ 2^b.val*41^c.val*anchors j < 36258) →
    2^b.val*41^c.val*anchors j ∈ keys := by decide +kernel

theorem key {k b c : Nat} (j : Fin 8) (hb : 1≤b)
    (form : k = 2^b*41^c*anchors j) (hk : k<36258) : k ∈ keys := by
  have hu : 0 < 2^b := Nat.pow_pos (by decide)
  have hv : 0 < 41^c := Nat.pow_pos (by decide)
  have high : 2^b*41^c ≤ k := form ▸ Nat.le_mul_of_pos_right _ (anchor_pos j)
  have h1 : 2^b ≤ k := Nat.le_trans (Nat.le_mul_of_pos_right _ hv) high
  have h2 : 41^c ≤ k := Nat.le_trans (Nat.le_mul_of_pos_left _ hu) high
  have bx : b<16 := by
    apply Nat.lt_of_not_ge
    intro h
    have x : 2^16 ≤ 2^b := Nat.pow_le_pow_right (by decide) h
    omega
  have cx : c<3 := by
    apply Nat.lt_of_not_ge
    intro h
    have x : 41^3 ≤ 41^c := Nat.pow_le_pow_right (by decide) h
    omega
  rw [form]
  exact tableKeys j ⟨b,bx⟩ ⟨c,cx⟩ ⟨hb,form ▸ hk⟩

private def witness (i : Fin 5) (k : Nat) : Nat :=
  (witnessRow i)[keys.idxOf k]?.getD 0

private theorem checked : ∀ i : Fin 5, keys.all (fun k =>
    let p := k*child i-1
    let d := witness i k
    decide (p≤18128 ∨ p ∈ candidates i ∨ (1<d ∧ d<p ∧ p%d=0))) = true := by
  decide +kernel

/-- Complete for the small multipliers. Surviving primes are listed; each
excluded composite has an independently checked proper divisor. -/
theorem classify {p k b c : Nat} (i : Fin 5) (j : Fin 8) (hb : 1≤b)
    (eqp : p+1=k*child i) (eqk : k=2^b*41^c*anchors j)
    (large : 18128<p) (prime : ∀ d, 1<d → d<p → p%d≠0) :
    36258≤k ∨ p ∈ candidates i := by
  by_cases hk : k<36258
  · have he := List.all_eq_true.mp (checked i) k (key j hb eqk hk)
    have hsize : k*child i-1=p := by omega
    simp only [decide_eq_true_eq,hsize] at he
    rcases he with h|h|⟨h1,h2,h3⟩
    · omega
    · exact Or.inr h
    · exact (prime _ h1 h2 h3).elim
  · omega

end Supplier8191
