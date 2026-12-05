import Init

namespace A087597.W125.TerminalDigits

def tri (n : Nat) := n*(n+1)/2

def gap (a b : Nat) := (a-b)+(b-a)

def difference (n : Nat) : Nat :=
  if h : n<10 then 0 else gap (n%10) (n/10%10) + 10*difference (n/10)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def rep (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 10*rep d k+d

private theorem tri_mod (n k : Nat) :
    tri n % k = ((n%(2*k))*((n%(2*k)+1)%(2*k))%(2*k))/2 := by
  have h : (n+1)%(2*k) = (n%(2*k)+1)%(2*k) := by
    rw [Nat.add_mod n 1, Nat.add_mod (n%(2*k)) 1, Nat.mod_mod]
  unfold tri
  rw [← Nat.mod_mul_right_div_self, Nat.mul_mod, h]

private theorem triangle_residues (j : Nat) :
    tri j % 5 = 0 ∨ tri j % 5 = 1 ∨ tri j % 5 = 3 := by
  rw [tri_mod j 5]
  let t : Fin 10 := ⟨j%10, Nat.mod_lt _ (by decide)⟩
  have tab : ∀ t : Fin 10, let a := (t.val*((t.val+1)%10)%10)/2; a=0 ∨ a=1 ∨ a=3 := by decide
  exact tab t

theorem bad_last_edge (m j : Nat) (hm : 10≤m)
    (h : gap (m%10) (m/10%10)%5 = 2 ∨ gap (m%10) (m/10%10)%5 = 4) :
    difference m ≠ tri j := by
  rw [difference.eq_def, dif_neg (by omega : ¬m<10)]
  have := triangle_residues j
  omega

theorem two_terminal_words (m j : Nat) (h : m%100=53 ∨ m%100=90) :
    difference m ≠ tri j := by
  apply bad_last_edge m j (by omega)
  rcases h with h|h
  · have hu : m%10=3 := by omega
    have ht : m/10%10=5 := by omega
    rw [hu,ht]
    decide
  · have hu : m%10=0 := by omega
    have ht : m/10%10=9 := by omega
    rw [hu,ht]
    decide

private theorem rep_mod (d k : Nat) : rep d (k+3)%200 = 111*d%200 := by
  change (10*(10*(10*rep d k+d)+d)+d)%200=111*d%200
  omega

theorem four_repdigit_families (d k j : Nat) (hd : d=2 ∨ d=4 ∨ d=5 ∨ d=7) :
    difference (tri (rep d (k+3))) ≠ tri j := by
  apply two_terminal_words
  simp only [tri_mod, show 2*100=200 by decide, rep_mod]
  rcases hd with h|h|h|h <;> subst d <;> decide

private def bounded : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n<10 then 0 else gap (n%10) (n/10%10) + 10*bounded k (n/10)

private theorem bounded_eq (k n : Nat) (h : n<10^k) : bounded k n = difference n := by
  induction k generalizing n with
  | zero =>
    have hn : n=0 := by simpa using h
    subst n
    rw [difference.eq_def, dif_pos (by decide : 0<10)]
    rfl
  | succ k ih =>
    rw [bounded, difference.eq_def]
    by_cases hs : n<10
    · simp [hs]
    · simp only [if_neg hs, dif_neg hs]
      have hdiv : n/10<10^k := by
        rw [Nat.pow_succ] at h
        omega
      rw [ih _ hdiv]

private theorem small_nontriangles (x j : Nat) (h : x=4 ∨ x=9 ∨ x=32 ∨ x=414 ∨ x=303) : x≠tri j := by
  intro he
  have rr5 := triangle_residues j
  rw [← he] at rr5
  rcases h with e|e|e|e|e <;> subst x <;> try omega
  have rr7 : tri j%7≠2 := by
    rw [tri_mod j 7]
    have tab : ∀ t : Fin 14, (t.val*((t.val+1)%14)%14)/2≠2 := by decide
    exact tab ⟨j%14,Nat.mod_lt _ (by decide)⟩
  omega

theorem four_complete (d k : Nat) (hd : d=2 ∨ d=4 ∨ d=5 ∨ d=7) (hk : 0<k) :
    (∃ j, difference (tri (rep d k)) = tri j) ↔ k=1 ∧ d≠5 := by
  constructor
  · rintro ⟨j,he⟩
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        refine ⟨rfl, ?_⟩
        intro h5
        subst d
        have hv : difference (tri (rep 5 1))=4 := by
          rw [← bounded_eq 5 _ (by decide)]
          decide
        exact small_nontriangles 4 j (by decide) (hv.symm.trans he)
      | succ k =>
        cases k with
        | zero =>
          have hn : difference (tri (rep d 2))=4 ∨ difference (tri (rep d 2))=9 ∨
              difference (tri (rep d 2))=32 ∨ difference (tri (rep d 2))=414 ∨
              difference (tri (rep d 2))=303 := by
            rcases hd with h|h|h|h <;> subst d <;> rw [← bounded_eq 5 _ (by decide)] <;> decide
          exact False.elim (small_nontriangles _ j hn he)
        | succ k => exact False.elim (four_repdigit_families _ _ _ hd he)
  · rintro ⟨rfl,hn⟩
    rcases hd with h|h|h|h <;> subst d
    · exact ⟨0, by rw [← bounded_eq 5 _ (by decide)]; decide⟩
    · exact ⟨1, by rw [← bounded_eq 5 _ (by decide)]; decide⟩
    · exact False.elim (hn rfl)
    · exact ⟨3, by rw [← bounded_eq 5 _ (by decide)]; decide⟩

#print axioms A087597.W125.TerminalDigits.four_complete

#print axioms A087597.W125.TerminalDigits.bad_last_edge
#print axioms A087597.W125.TerminalDigits.two_terminal_words
#print axioms A087597.W125.TerminalDigits.four_repdigit_families
end A087597.W125.TerminalDigits
