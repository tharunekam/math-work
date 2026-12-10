import ClassifierStripGeometry

/-! # Every pair of distinct sites within six consecutive rungs is separated.
For a possible overlap at span six the heights must sum to four.
Session sess-20261210-0059-a615. -/
namespace Cage70.Strip

def apart (a b : Site) : Prop :=
  (a.1.val < b.1.val ∧
    (a.1.val + 6 ≠ b.1.val ∨ a.2.val + b.2.val ≠ 4)) ∨
    (a.1 = b.1 ∧ a.2.val < b.2.val)

instance (a b : Site) : Decidable (apart a b) := by unfold apart; infer_instance

def bottom (a b : Site) := decide (a.2.val + b.2.val ≤ 4)
def dropLen (a b : Site) : ℕ := if bottom a b then a.2.val else 4 - a.2.val

def walkLen (a b : Site) : ℕ :=
  if a.1 = b.1 then b.2.val - a.2.val
  else dropLen a b + (b.1.val - a.1.val) +
    (if bottom a b then b.2.val else 4 - b.2.val)

def route (a b : Site) (t : ℕ) : Site :=
  let bit := bottom a b
  let p := dropLen a b
  let span := b.1.val - a.1.val
  if a.1 = b.1 then (a.1,Fin.ofNat 5 (a.2.val+t))
  else if t ≤ p then (a.1,Fin.ofNat 5 (if bit then a.2.val-t else a.2.val+t))
  else if t ≤ p + span then
    (Fin.ofNat 7 (a.1.val + (t-p)),if bit then 0 else 4)
  else (b.1,Fin.ofNat 5 (if bit then t-(p+span) else 4-(t-(p+span))))

def checkRoute (a b : Site) : Bool :=
  if apart a b then
    let k := walkLen a b
    let v := route a b
    decide (0 < k ∧ k ≤ 9 ∧ v 0 = a ∧ v k = b) &&
      (List.range k).all (fun t => decide (Step (v t) (v (t+1)))) &&
      (List.range (k-1)).all (fun t => decide (v t ≠ v (t+2)))
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem routes_valid (i j : Fin 7) (p q : Fin 5) :
    checkRoute (i,p) (j,q) = true := by
  revert i j p q
  decide +kernel

theorem sites_distinct {α : Type*} {adj : α → α → Prop} {F : Site → α}
    (g : NoShort adj) (h : Immersed adj F) {a b : Site} (hab : apart a b) :
    F a ≠ F b := by
  have ok : checkRoute a b = true := routes_valid a.1 b.1 a.2 b.2
  simp only [checkRoute, if_pos hab, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨pos,short,first,last⟩,walk⟩,nb⟩ := ok
  have e := endpoints g h (route a b) (walkLen a b) pos short walk
    (fun i hi => nb i (by omega))
  rwa [first,last] at e

theorem height_sum {α : Type*} {adj : α → α → Prop} {F : Site → α}
    (g : NoShort adj) (h : Immersed adj F) (p q : Fin 5) (e : F (6,p) = F (0,q)) :
    p.val + q.val = 4 := by
  by_contra bad
  exact sites_distinct g h (a:=(0,q)) (b:=(6,p))
    (Or.inl ⟨show (0:ℕ) < 6 by decide,Or.inr (show q.val + p.val ≠ 4 by omega)⟩) e.symm

theorem first_six {α : Type*} {adj : α → α → Prop} {F : Site → α}
    (g : NoShort adj) (h : Immersed adj F) {a b : Site}
    (ha : a.1.val < 6) (hb : b.1.val < 6) (e : F a = F b) : a = b := by
  by_contra ne
  have sep : apart a b ∨ apart b a := by
    unfold apart
    have dis : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
      by_contra! eq
      exact ne (Prod.ext eq.1 eq.2)
    omega
  exact sep.elim (fun s => sites_distinct g h s e) (fun s => sites_distinct g h s e.symm)

end Cage70.Strip
#print axioms Cage70.Strip.routes_valid
#print axioms Cage70.Strip.height_sum
#print axioms Cage70.Strip.first_six
