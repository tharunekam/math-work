import ShortRank

namespace A257926Finite.Legendre

namespace RankPacket

def rangeSum (small data : ℕ → ℕ) (x start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rangeSum small data x start n + Machine.fixedChild small data x (start+n)

theorem sum_join (small data : ℕ → ℕ) (x start m n : ℕ) :
    rangeSum small data x start (m+n) =
      rangeSum small data x start m + rangeSum small data x (start+m) n := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    change rangeSum small data x start (m+n) + Machine.fixedChild small data x (start+(m+n)) =
      rangeSum small data x start m +
        (rangeSum small data x (start+m) n + Machine.fixedChild small data x ((start+m)+n))
    simp only [ih, Nat.add_assoc]

theorem sum_zero (small data : ℕ → ℕ) (x n : ℕ) :
    rangeSum small data x 0 n = Machine.totalFixedLoss small data x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rangeSum small data x 0 n + Machine.fixedChild small data x (0+n) =
      Machine.totalFixedLoss small data x n + Machine.fixedChild small data x n
    rw [ih, Nat.zero_add]

/-- A packet records both obligations for a strictly bounded interval of children. -/
structure Packet (small data : ℕ → ℕ) (x start count value : ℕ) : Prop where
  checks : allOK (Machine.checkedFixedChild small data x) count start = true
  sum : rangeSum small data x start count = value

def packetTest (small data : ℕ → ℕ) (x start count value : ℕ) : Bool :=
  allOK (Machine.checkedFixedChild small data x) count start &&
    decide (rangeSum small data x start count = value)

theorem tested {small data : ℕ → ℕ} {x start count value : ℕ}
    (h : packetTest small data x start count value = true) : Packet small data x start count value := by
  unfold packetTest at h
  rw [Bool.and_eq_true] at h
  exact ⟨h.1, of_decide_eq_true h.2⟩

theorem combine {small data : ℕ → ℕ} {x start m n u v : ℕ}
    (left : Packet small data x start m u) (right : Packet small data x (start+m) n v) :
    Packet small data x start (m+n) (u+v) := by
  refine ⟨joinOK m n start left.checks right.checks, ?_⟩
  rw [sum_join, left.sum, right.sum]

open OMA.S_oeis_a257926

theorem ranked (data : ℕ → ℕ) (a x rank total : ℕ) (hp : x.Prime)
    (hb : WithinTable a x) (h : Packet ShortPi.inclusive data x 0 a total)
    (hn : wheel x - total + (a+5) - 1 = rank) : prime rank = x := by
  apply rank_from_short_cells data a x rank hp hb h.checks
  rw [← sum_zero, h.sum]
  exact hn

end RankPacket

end A257926Finite.Legendre
