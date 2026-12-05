import Rule30WestClockPivots

/-! Even white-boundary phase complexity: a complementary clock can branch
only where both of its fastest-ray white parities vanish. The bound is
uniform in time and does not assume that the paired strip is deterministic. -/

namespace W51.EvenClockPair
open W51.WestClockPivots

/-- At even width, the odd positions and the left bit determine the
whole initial row if the right boundary traces agree. -/
theorem odds_recover {x y : Rows} (hx : Follows x) (hy : Follows y)
    (t m : ℕ) (left : x t 0 = y t 0)
    (right : ∀ h, x (t+h) (2*m+2) = y (t+h) (2*m+2))
    (odds : ∀ q : Fin (m+1), x t (2*q.val+1) = y t (2*q.val+1)) :
    ∀ j, j ≤ 2*m+2 → x t j = y t j := by
  have sx : Follows (fun t j => x t (j+1)) := by
    intro u j
    exact hx u (j+1)
  have sy : Follows (fun t j => y t (j+1)) := by
    intro u j
    exact hy u (j+1)
  have recover := even_coordinates_recover sx sy t m
    (fun h hh => odds ⟨h, by omega⟩) (fun h _ => right h)
  intro j hj
  cases j with
  | zero => exact left
  | succ j => exact recover j (by omega)

private theorem next_rest {x y : Rows} (hx : Follows x) (hy : Follows y)
    (t m : ℕ) (row : ∀ j, j ≤ 2*m+2 → x t j = y t j) :
    ∀ j, 1 < j → j ≤ 2*m+2 → x (t+1) j = y (t+1) j := by
  intro j hj hb
  obtain ⟨a, rfl⟩ : ∃ a, j = a+2 := ⟨j-2, by omega⟩
  rw [hx, hy, row a (by omega), row (a+1) (by omega), row (a+2) hb]

/-- A fork of the next input at an even boundary forces zero white
parity on the common ray. -/
theorem fork_erases {x y : Rows} (hx : Follows x) (hy : Follows y)
    (t m : ℕ) (row : ∀ j, j ≤ 2*m+2 → x t j = y t j)
    (left : x (t+1) 0 = y (t+1) 0)
    (right : x (t+1+(m+1)) (2*m+2) = y (t+1+(m+1)) (2*m+2))
    (fork : x (t+1) 1 ≠ y (t+1) 1) :
    whiteParity x (t+1) (m+1) = false := by
  have h := even_boundary_parity hx hy (t+1) (m+1) left fork
    (fun j hj hb => next_rest hx hy t m row j hj (by omega))
  rw [show 2*(m+1)=2*m+2 by omega, right] at h
  generalize y (t+1+(m+1)) (2*m+2) = bit at h
  cases bit <;> exact h.symm

private theorem row_next {x y : Rows} (hx : Follows x) (hy : Follows y)
    (t m : ℕ) (row : ∀ j, j ≤ 2*m+2 → x t j = y t j)
    (left : x (t+1) 0 = y (t+1) 0)
    (one : x (t+1) 1 = y (t+1) 1) :
    ∀ j, j ≤ 2*m+2 → x (t+1) j = y (t+1) j := by
  intro j hj
  by_cases h0 : j=0
  · simpa [h0] using left
  by_cases h1 : j=1
  · simpa [h1] using one
  exact next_rest hx hy t m row j (by omega) hj

/-- If neither paired ray can simultaneously erase, two complementary
histories that start with equal paired states have equal future input traces. -/
theorem paired_trace {x y u v : Rows} (hx : Follows x) (hy : Follows y)
    (hu : Follows u) (hv : Follows v) (m : ℕ)
    (lx : ∀ t, x t 0 = y t 0) (lu : ∀ t, u t 0 = v t 0)
    (rx : ∀ t, x t (2*m+2) = y t (2*m+2))
    (ru : ∀ t, u t (2*m+2) = v t (2*m+2))
    (oppX : ∀ t, u t 1 = !(x t 1)) (oppY : ∀ t, v t 1 = !(y t 1))
    (observe : ∀ t, whiteParity x (t+1) (m+1) = true ∨
                    whiteParity u (t+1) (m+1) = true)
    (initialX : ∀ j, j ≤ 2*m+2 → x 0 j = y 0 j)
    (initialU : ∀ j, j ≤ 2*m+2 → u 0 j = v 0 j) :
    (fun t => x t 1) = (fun t => y t 1) := by
  have all : ∀ t, (∀ j, j ≤ 2*m+2 → x t j = y t j) ∧
                  (∀ j, j ≤ 2*m+2 → u t j = v t j) := by
    intro t
    induction t with
    | zero => exact ⟨initialX, initialU⟩
    | succ t ih =>
      have eqX : x (t+1) 1 = y (t+1) 1 := by
        by_contra ne
        have neU : u (t+1) 1 ≠ v (t+1) 1 := by
          rw [oppX, oppY]
          intro same
          apply ne
          simpa using congrArg (fun b : Bool => !b) same
        have eraseX := fork_erases hx hy t m ih.1 (lx _) (rx _) ne
        have eraseU := fork_erases hu hv t m ih.2 (lu _) (ru _) neU
        rcases observe t with h | h
        · rw [eraseX] at h
          contradiction
        · rw [eraseU] at h
          contradiction
      have eqU : u (t+1) 1 = v (t+1) 1 := by rw [oppX, oppY, eqX]
      exact ⟨row_next hx hy t m ih.1 (lx _) eqX,
        row_next hu hv t m ih.2 (lu _) eqU⟩
  exact funext (fun t => (all t).1 1 (by omega))

/-- At even width 2m+2, encode the paired initial strip by its odd
coordinates, omitting the redundant complementary low bit. If at
least one ray is observable at every step, there are at most
2^(2m+1) distinct first-input phase traces. -/
theorem phase_card (n m : ℕ) (z w : Fin n → Rows)
    (lawZ : ∀ a, Follows (z a)) (lawW : ∀ a, Follows (w a))
    (leftZ : ∀ a t, z a t 0 = false) (leftW : ∀ a t, w a t 0 = false)
    (rightZ : ∀ a t, z a t (2*m+2) = false)
    (rightW : ∀ a t, w a t (2*m+2) = false)
    (opp : ∀ a t, w a t 1 = !(z a t 1))
    (observe : ∀ a t, whiteParity (z a) (t+1) (m+1) = true ∨
                      whiteParity (w a) (t+1) (m+1) = true)
    (distinct : Function.Injective (fun a => fun t => z a t 1)) :
    n ≤ 2^(m+1)*2^m := by
  let encode (a : Fin n) : (Fin (m+1) → Bool) × (Fin m → Bool) :=
    (fun q => z a 0 (2*q.val+1), fun q => w a 0 (2*(q.val+1)+1))
  have inj : Function.Injective encode := by
    intro a b eq
    have eZ (q : Fin (m+1)) : z a 0 (2*q.val+1) = z b 0 (2*q.val+1) :=
      congrFun (congrArg Prod.fst eq) q
    have eW (q : Fin (m+1)) : w a 0 (2*q.val+1) = w b 0 (2*q.val+1) := by
      by_cases h : q.val=0
      · have ez := eZ ⟨0, by omega⟩
        change z a 0 1 = z b 0 1 at ez
        rw [h]
        change w a 0 1 = w b 0 1
        rw [opp, opp, ez]
      · have e := congrFun (congrArg Prod.snd eq) (⟨q.val-1, by omega⟩ : Fin m)
        change w a 0 (2*(q.val-1+1)+1) = w b 0 (2*(q.val-1+1)+1) at e
        rw [show q.val-1+1=q.val by omega] at e
        exact e
    have lx t := (leftZ a t).trans (leftZ b t).symm
    have lu t := (leftW a t).trans (leftW b t).symm
    have rx t := (rightZ a t).trans (rightZ b t).symm
    have ru t := (rightW a t).trans (rightW b t).symm
    apply distinct
    exact paired_trace (lawZ a) (lawZ b) (lawW a) (lawW b) m lx lu rx ru
      (opp a) (opp b) (observe a)
      (odds_recover (lawZ a) (lawZ b) 0 m (lx 0) (fun h => by simpa only [Nat.zero_add] using rx h) eZ)
      (odds_recover (lawW a) (lawW b) 0 m (lu 0) (fun h => by simpa only [Nat.zero_add] using ru h) eW)
  have count := Fintype.card_le_of_injective encode inj
  simpa using count

/-- Contrapositive, on the actual singleton rows. Too many distinct
complementary phase traces force an actual simultaneous erasure, not
just a possible fork in an abstract transition graph. -/
theorem singleton_double_erasure (n m Q : ℕ)
    (A : Fin n → ℤ) (N : Fin n → ℕ)
    (big : 2^(m+1)*2^m < n)
    (leftZ : ∀ a t, singleton (A a) (N a) t 0 = false)
    (leftW : ∀ a t, singleton (A a - (Q : ℤ)) (N a+Q) t 0 = false)
    (rightZ : ∀ a t, singleton (A a) (N a) t (2*m+2) = false)
    (rightW : ∀ a t, singleton (A a - (Q : ℤ)) (N a+Q) t (2*m+2) = false)
    (opp : ∀ a t, singleton (A a - (Q : ℤ)) (N a+Q) t 1 =
                    !(singleton (A a) (N a) t 1))
    (distinct : Function.Injective (fun a => fun t => singleton (A a) (N a) t 1)) :
    ∃ a t, whiteParity (singleton (A a) (N a)) (t+1) (m+1) = false ∧
           whiteParity (singleton (A a - (Q : ℤ)) (N a+Q)) (t+1) (m+1) = false := by
  by_contra no
  have obs : ∀ a t, whiteParity (singleton (A a) (N a)) (t+1) (m+1) = true ∨
      whiteParity (singleton (A a - (Q : ℤ)) (N a+Q)) (t+1) (m+1) = true := by
    intro a t
    cases h : whiteParity (singleton (A a) (N a)) (t+1) (m+1) with
    | true => exact Or.inl rfl
    | false =>
      cases h' : whiteParity (singleton (A a - (Q : ℤ)) (N a+Q)) (t+1) (m+1) with
      | true => exact Or.inr rfl
      | false => exact False.elim (no ⟨a,t,h,h'⟩)
  exact (Nat.not_le_of_gt big) (phase_card n m
    (fun a => singleton (A a) (N a))
    (fun a => singleton (A a - (Q : ℤ)) (N a+Q))
    (fun a => singleton_follows _ _) (fun a => singleton_follows _ _)
    leftZ leftW rightZ rightW opp obs distinct)

end W51.EvenClockPair
