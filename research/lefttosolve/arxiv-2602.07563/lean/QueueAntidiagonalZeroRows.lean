import QueueAntidiagonalStages

noncomputable section
namespace WastlundQueueAntidiagonalAtom

open WastlundQueueHoldingProducts WastlundQueueAntidiagonalRow WastlundQueueAntidiagonalStages

/-- Total weight carried by the empty residual list. -/
def emptyMass : List Atom → ℝ
  | [] => 0
  | p::ps => (if p.scales=[] then p.weight else 0) + emptyMass ps

theorem mass_append (as bs : List Atom) :
    emptyMass (as++bs) = emptyMass as + emptyMass bs := by
  induction as with
  | nil => simp [emptyMass]
  | cons p ps ih => simp [emptyMass,ih,add_assoc]

private theorem mass_push_empty (b : ℝ) (ps : List Atom) :
    emptyMass (push b [] ps) = b*emptyMass ps := by
  induction ps with
  | nil => simp [push,emptyMass]
  | cons p ps ih =>
    change (if []++p.scales=[] then b*p.weight else 0)+emptyMass (push b [] ps) = _
    by_cases h : p.scales=[] <;> simp [emptyMass,ih,h,mul_add]

private theorem mass_push_mark (b a : ℝ) (ps : List Atom) :
    emptyMass (push b [a] ps) = 0 := by
  induction ps with
  | nil => simp [push,emptyMass]
  | cons p ps ih =>
    change (if [a]++p.scales=[] then b*p.weight else 0)+emptyMass (push b [a] ps) = _
    simp [ih]

private theorem tails_mark (b a : ℝ) (ps : List Atom) :
    tails (push b [a] ps) = push b [] ps := by
  simp [tails,push,List.map_map,Function.comp_def]

private theorem tails_scale (b : ℝ) (ps : List Atom) :
    tails (push b [] ps) = push b [] (tails ps) := by
  simp [tails,push,List.map_map,Function.comp_def]

private theorem down_noempty (nu : ℕ) (c : ℝ) (e : ℕ → List Atom) (len r : ℕ) :
    emptyMass (down nu c e len r) = 0 := by
  cases len with
  | zero => rfl
  | succ l => rw [down,mass_push_mark]

private theorem down_tail_mass (nu : ℕ) (c : ℝ) (e : ℕ → List Atom) (len r : ℕ) :
    emptyMass (tails (down nu c e (len+1) r)) = (base nu r)⁻¹ * emptyMass (e r) := by
  rw [down,tails_mark,mass_push_empty,mass_append,mass_push_empty,down_noempty,mul_zero,add_zero]

private theorem peel_noempty {b a : ℝ} (ha : a ≠ 0) (ps : List Atom) (h : emptyMass ps=0) :
    emptyMass (peel b a ps) = (b/a)*emptyMass (tails ps) := by
  by_cases he : a=b
  · subst b
    simp [peel,ha]
  · rw [peel,if_neg he,mass_append,mass_push_empty,mass_push_empty,h,mul_zero,add_zero]

/-- An atom ending with nobody alive has a one-particle death at this stage. -/
theorem zero_endpoint (m n k i : ℕ) :
    emptyMass (remaining m n k (i+1) 0) =
      (base (m-(i+1)) 0)⁻¹ * emptyMass (remaining m n k i 0) := by
  change emptyMass (peel _ _ (row (i+1) _ _ _ 0)) = _
  rw [show (0 : ℕ)-1=0 by decide,peel,if_pos rfl,row,down_tail_mass]

/-- A positive zero-residual endpoint has a single horizon expiry, followed by erasure. -/
theorem positive_endpoint {m n k i r : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (hr : r ≤ i) :
    emptyMass (remaining m n k (i+1) (r+1)) =
      ((m-(i+1) : ℕ) : ℝ)/(((r : ℝ)+1)*base (m-(i+1)) 0) *
        emptyMass (remaining m n k i r) := by
  let nu := m-(i+1)
  let c := rowScale m n k (i+1)
  let e := remaining m n k i
  have hc : 0 < c := row_scale_pos hk hm hn (by omega)
  have hL : i+1-r=(i-r)+1 := by omega
  change emptyMass (peel (mark nu 0 c) (mark nu ((r+1)-1) c) (row (i+1) nu c e (r+1))) = _
  rw [Nat.add_sub_cancel,row,hL,peel_noempty (mark_pos nu r hc).ne' _
    (by rw [mass_push_empty,down_noempty,mul_zero]),
    tails_scale,mass_push_empty,down_tail_mass]
  have hb := base_pos nu r
  have hb' := base_pos nu 0
  have hpop : 0 < (r : ℝ)+1 := by positivity
  change (mark nu 0 c / mark nu r c) * ((nu : ℝ)*((base nu r)⁻¹*emptyMass (e r))) =
    (nu : ℝ)/(((r : ℝ)+1)*base nu 0)*emptyMass (e r)
  unfold mark
  push_cast
  simp only [zero_add,one_div]
  field_simp [hc.ne',hb.ne',hb'.ne',hpop.ne'] <;> ring

end WastlundQueueAntidiagonalAtom
