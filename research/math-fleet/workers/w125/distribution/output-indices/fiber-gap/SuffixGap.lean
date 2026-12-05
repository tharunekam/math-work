import TerminalDigits

namespace A087597.W125.SuffixGap
open A087597.W125.TerminalDigits

def bad (y : Nat) : Prop := y=916 ∨ y=920 ∨ y=925 ∨ y=970 ∨ y=975 ∨ y=986

private instance (y : Nat) : Decidable (bad y) := by unfold bad; infer_instance

private theorem split_edge (x : Nat) (hp : 0<difference x) :
    difference x=gap (x%10) (x/10%10)+10*difference (x/10) := by
  by_cases h : x<10
  · rw [difference.eq_def,dif_pos h] at hp
    omega
  · rw [difference.eq_def,dif_neg h]

private theorem gap_lt (x y : Nat) (hx : x<10) (hy : y<10) : gap x y<10 := by
  unfold gap; omega

private theorem inverse_terminal (a b c d : Fin 10)
    (h : bad (100*gap c.val d.val+10*gap b.val c.val+gap a.val b.val)) : a.val%5=2 := by
  have lower : 900≤100*gap c.val d.val+10*gap b.val c.val+gap a.val b.val := by
    unfold bad at h; omega
  have g₁ := gap_lt a.val b.val a.isLt b.isLt
  have g₂ := gap_lt b.val c.val b.isLt c.isLt
  have g₃ := gap_lt c.val d.val c.isLt d.isLt
  have nine : gap c.val d.val=9 := by omega
  have ext : (c.val=0 ∧ d.val=9) ∨ (c.val=9 ∧ d.val=0) := by
    have := c.isLt
    have := d.isLt
    unfold gap at nine
    omega
  have tab : ∀ a b : Fin 10,
      bad (900+10*gap b.val 0+gap a.val b.val) ∨
      bad (900+10*gap b.val 9+gap a.val b.val) → a.val%5=2 := by decide
  apply tab a b
  rw [nine] at h
  rcases ext with ⟨hc,_⟩|⟨hc,_⟩
  · exact Or.inl (by simpa only [hc] using h)
  · exact Or.inr (by simpa only [hc] using h)

theorem ends_in_two_mod_five (x : Nat) (hb : bad (difference x%1000)) : x%5=2 := by
  have large : 900≤difference x := by unfold bad at hb; omega
  have h₁ := split_edge x (by omega)
  have g₁ := gap_lt (x%10) (x/10%10) (by omega) (by omega)
  have h₂ := split_edge (x/10) (by omega)
  have g₂ := gap_lt (x/10%10) (x/10/10%10) (by omega) (by omega)
  have h₃ := split_edge (x/10/10) (by omega)
  have g₃ := gap_lt (x/10/10%10) (x/10/10/10%10) (by omega) (by omega)
  have suffix : difference x%1000=100*gap (x/10/10%10) (x/10/10/10%10)
      +10*gap (x/10%10) (x/10/10%10)+gap (x%10) (x/10%10) := by omega
  rw [suffix] at hb
  have result := inverse_terminal ⟨x%10, by omega⟩ ⟨x/10%10, by omega⟩
    ⟨x/10/10%10, by omega⟩ ⟨x/10/10/10%10, by omega⟩ hb
  change (x%10)%5=2 at result
  omega

private theorem tri_mod (n k : Nat) :
    tri n % k = ((n%(2*k))*((n%(2*k)+1)%(2*k))%(2*k))/2 := by
  have h : (n+1)%(2*k) = (n%(2*k)+1)%(2*k) := by
    rw [Nat.add_mod n 1, Nat.add_mod (n%(2*k)) 1, Nat.mod_mod]
  unfold tri
  rw [← Nat.mod_mul_right_div_self, Nat.mul_mod, h]

theorem no_triangular_source (n : Nat) : ¬bad (difference (tri n)%1000) := by
  intro h
  have never : tri n%5≠2 := by
    rw [tri_mod]
    have tab : ∀ t : Fin 10, (t.val*((t.val+1)%10)%10)/2≠2 := by decide
    exact tab ⟨n%10,Nat.mod_lt _ (by decide)⟩
  exact never (ends_in_two_mod_five (tri n) h)

def classes : List Nat := [88,240,325,340,384,536,549,649,708,715,774,916,
  1083,1225,1284,1291,1350,1450,1463,1615,1659,1674,1759,1911]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem exact_classes (j : Nat) : bad (tri j%1000) ↔ j%2000∈classes := by
  have period : tri j%1000=tri (j%2000)%1000 := by
    rw [tri_mod j 1000,tri_mod (j%2000) 1000]
    change _=((j%2000%2000)*((j%2000%2000+1)%2000)%2000)/2
    rw [Nat.mod_mod]
  have table : ∀ a : Fin 40, ∀ b : Fin 50,
      bad (tri (50*a.val+b.val)%1000) ↔ 50*a.val+b.val∈classes := by decide
  rw [period]
  have h := table ⟨j%2000/50,by omega⟩ ⟨j%50,by omega⟩
  change bad (tri (50*(j%2000/50)+j%50)%1000) ↔ 50*(j%2000/50)+j%50∈classes at h
  rwa [show 50*(j%2000/50)+j%50=j%2000 by omega] at h

theorem gap_for_all_lengths (j : Nat) (h : j%2000∈classes) :
    ∀ n, difference (tri n)≠tri j := by
  intro n eq
  have bad_input := (exact_classes j).2 h
  rw [← eq] at bad_input
  exact no_triangular_source n bad_input

#print axioms ends_in_two_mod_five
#print axioms no_triangular_source
#print axioms exact_classes
#print axioms gap_for_all_lengths
end A087597.W125.SuffixGap
