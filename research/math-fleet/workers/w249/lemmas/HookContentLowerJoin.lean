import HookContentLowerCandidate

/-! # Following an unchanged hook below the new endpoint until it joins the new path -/

namespace TableauFleet

/-- Outside the endpoint column, both the old and the new reverse walks follow
the same tested predecessor until they enter the region controlled by the new path. -/
theorem hcFollow_lower {μ : YoungDiagram} {t u : HCGrid} {oldP p e : Cell}
    (oldCol : oldP.2 = p.2) (pcol : p.2 ≤ e.2) (prow : p.1 ≤ e.1)
    (unchanged : ∀ z, e.1 < z.1 ∨ e.2 < z.2 → u z = t z)
    (join : ∀ a ∈ μ.cells, p.2 ≤ a.2 → a.2 ≤ e.2 → e.1 ≤ a.1 →
       ∀ n, hcRank a ≤ n → ∃ ys, hcBackPath μ.cells u p n a = some ys)
    (n : ℕ) (a : Cell) (xs : List Cell) (tr : HCComparedTrace μ.cells t oldP a xs)
    (ha : a ∈ μ.cells) (rank : hcRank a ≤ n)
    (near : a.2 ≤ e.2 → e.1 ≤ a.1)
    (side : ∀ z ∈ xs, e.2 < z.2 → e.1 < z.1) :
    ∃ ys, hcBackPath μ.cells u p n a = some ys ∧
      ∀ z ∈ ys, e.2 < z.2 → e.1 < z.1 := by
  induction n generalizing a xs with
  | zero =>
    have ap := tr.trace.pivot_le.2
    have x : a.1 + a.2 ≤ 0 := rank
    have close : a.2 ≤ e.2 := by omega
    obtain ⟨ys,ok⟩ := join a ha (by omega) close (near close) 0 rank
    refine ⟨ys,ok,?_⟩
    intro z hz east
    have bound := ((hcBackPath_compared _ _ _ _ _ _ ok).trace.le_start z hz).2
    omega
  | succ n ih =>
    have ap := tr.trace.pivot_le.2
    by_cases close : a.2 ≤ e.2
    · obtain ⟨ys,ok⟩ := join a ha (by omega) close (near close) _ rank
      refine ⟨ys,ok,?_⟩
      intro z hz east
      have bound := ((hcBackPath_compared _ _ _ _ _ _ ok).trace.le_start z hz).2
      omega
    have east : e.2 < a.2 := by omega
    obtain ⟨rest,head⟩ := tr.trace.head
    have below : e.1 < a.1 := side a (by simp [head]) east
    have dirEq := hcBackDir_southeast (s := μ.cells) oldCol below east unchanged
    have different : a ≠ p := by intro eq; rw [eq] at east; omega
    have valid : ¬(a.1 < p.1 ∨ a.2 < p.2) := by omega
    cases tr with
    | done => omega
    | @west _ b tail edge dir next =>
      have dir' := dirEq.trans dir
      have bmem : b ∈ μ.cells := by
        rw [edge] at ha
        exact μ.up_left_mem le_rfl (Nat.le_succ _) ha
      have rank' : hcRank b ≤ n := by
        change a.1 + a.2 ≤ n+1 at rank
        change b.1+b.2 ≤ n
        rw [edge] at rank
        simp only [hcRight] at rank
        omega
      have lower : e.1 ≤ b.1 := by simpa only [edge,hcRight] using below.le
      have sidetail : ∀ z ∈ tail, e.2 < z.2 → e.1 < z.1 :=
        fun z hz => side z (List.mem_cons_of_mem _ hz)
      obtain ⟨ys,ok,hys⟩ := ih b tail next bmem rank' (fun _ => lower) sidetail
      have coord : (a.1,a.2-1) = b := by
        rw [edge]
        simp [hcRight]
      refine ⟨a::ys,?_,?_⟩
      · unfold hcBackDir at dir'
        simp only [hcBackPath, if_neg different, if_neg valid, dir']
        simp [coord, ok]
      · intro z hz he
        rcases List.mem_cons.mp hz with rfl | hz
        · exact below
        · exact hys z hz he
    | @north _ b tail edge dir next =>
      have dir' := dirEq.trans dir
      have bmem : b ∈ μ.cells := by
        rw [edge] at ha
        exact μ.up_left_mem (Nat.le_succ _) le_rfl ha
      have rank' : hcRank b ≤ n := by
        change a.1 + a.2 ≤ n+1 at rank
        change b.1+b.2 ≤ n
        rw [edge] at rank
        simp only [hcDown] at rank
        omega
      have east' : e.2 < b.2 := by simpa only [edge,hcDown] using east
      have sidetail : ∀ z ∈ tail, e.2 < z.2 → e.1 < z.1 :=
        fun z hz => side z (List.mem_cons_of_mem _ hz)
      obtain ⟨ys,ok,hys⟩ := ih b tail next bmem rank' (by intro h; omega) sidetail
      have coord : (a.1-1,a.2) = b := by
        rw [edge]
        simp [hcDown]
      refine ⟨a::ys,?_,?_⟩
      · unfold hcBackDir at dir'
        simp only [hcBackPath, if_neg different, if_neg valid, dir']
        simp [coord, ok]
      · intro z hz he
        rcases List.mem_cons.mp hz with rfl | hz
        · exact below
        · exact hys z hz he

end TableauFleet
