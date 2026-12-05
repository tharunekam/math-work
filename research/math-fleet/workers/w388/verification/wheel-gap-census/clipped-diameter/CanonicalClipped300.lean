import ClippedDiameter
import ClippedWindow300

/-! An unconditional concrete increment of the true canonical covering function. -/
namespace WheelClipped
open WheelClipWindow

private theorem old_row {x p : ℕ} (hx : 23≤x) (hp : p ∈ rows) : p≤x ∧ p.Prime := by
  have table : rows.all (fun q => decide (q≤23 ∧ q.Prime)) = true := by decide
  have info : p≤23 ∧ p.Prime := of_decide_eq_true (List.all_eq_true.mp table p hp)
  exact ⟨info.1.trans hx,info.2⟩

def shiftClass (base a p : ℕ) := (a+(p-1)*base)%p

private theorem shift_class_eq (base a p : ℕ) (pos : 0<p) :
    shiftClass base a p+base ≡ a [MOD p] := by
  have mul : (p-1)*base+base=p*base := by
    rw [← Nat.succ_mul, show (p-1).succ=p by omega]
  calc
    _ ≡ (a+(p-1)*base)+base [MOD p] := (Nat.mod_modEq _ p).add_right base
    _ = a+p*base := by rw [Nat.add_assoc,mul]
    _ ≡ a [MOD p] := by
      change (a+p*base)%p=a%p
      rw [Nat.add_mod]
      simp

theorem concrete_lower {x : ℕ} (hx : 23≤x) : 300 ≤ diameter x 59 := by
  classical
  apply (exact_threshold (m := 58)).mpr
  intro b S bounds good
  let a (p : ℕ) := if h : p≤x ∧ p.Prime then (good p h.1 h.2).choose else 0
  let f (p : ℕ) := shiftClass b (a p) p
  have room : ∀ p ∈ rows, f p<p := fun p hp => Nat.mod_lt _ (old_row hx hp).2.pos
  let xs := sieve f rows (List.range 300)
  have sub : S ⊆ xs.toFinset.image (fun j => b+j) := by
    intro n hn
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp (bounds hn)
    refine Finset.mem_image.mpr ⟨n-b,List.mem_toFinset.mpr ?_,by omega⟩
    apply mem_sieve_of_mem
    · exact List.mem_range.mpr (by omega)
    · intro p hp eq
      have pp := old_row hx hp
      have h : n-b ≡ f p [MOD p] := by
        change (n-b)%p=(f p)%p
        rwa [Nat.mod_eq_of_lt (room p hp)]
      have shifted := (h.add_right b).trans (shift_class_eq b (a p) p pp.2.pos)
      rw [show n-b+b=n by omega] at shifted
      have miss := (good p pp.1 pp.2).choose_spec.2 n hn
      exact miss (by simpa only [a,dif_pos pp] using shifted)
  have bound : S.card ≤ xs.length :=
    (Finset.card_le_card sub).trans (Finset.card_image_le.trans (List.toFinset_card_le xs))
  exact bound.trans (window300 f room)

theorem canonical_300 {x z : ℕ} {P : Finset ℕ} (old : 23≤x) (xz : x≤z)
    (room : 58≤P.card) (fresh : ∀ p ∈ P, x<p ∧ p≤z ∧ p.Prime) :
    Erdos687.Y x+300 ≤ Erdos687.Y z :=
  (Nat.add_le_add_left (concrete_lower old) (Erdos687.Y x)).trans
    (canonical_increment xz room fresh)

#print axioms concrete_lower
#print axioms canonical_300

end WheelClipped
