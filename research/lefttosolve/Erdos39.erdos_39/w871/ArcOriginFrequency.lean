prelude
import ArcOriginSelection

/-! Exact frequency of each physical mark in shifted circular low-digit arcs. -/

namespace Erdos39.ArcOriginSelection

/-- Enumerate the possible origins 0 through q−1, in decreasing order. -/
def originList : Nat → List Nat
  | 0 => []
  | n+1 => n :: originList n

theorem originList_length (n : Nat) : (originList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [originList, ih]

/-- Test whether the normalized residue s belongs to the width-w arc starting at u. -/
def accepts (q s w u : Nat) : Bool := decide ((s+q-u)%q < w)

private def count : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => count n f + (if f n then 1 else 0)

private theorem band_step (L H N : Nat) (hLH : L≤H) :
    min (N+1) H - min (N+1) L =
      (min N H - min N L) + (if L≤N ∧ N<H then 1 else 0) := by
  by_cases hL : N<L
  · simp only [Nat.min_eq_left (show N+1≤H by omega), Nat.min_eq_left (show N+1≤L by omega),
      Nat.min_eq_left (show N≤H by omega), Nat.min_eq_left (show N≤L by omega),
      if_neg (show ¬(L≤N ∧ N<H) by omega)]
    omega
  · by_cases hH : N<H
    · rw [Nat.min_eq_left (show N+1≤H by omega), Nat.min_eq_right (show L≤N+1 by omega),
        Nat.min_eq_left (show N≤H by omega), Nat.min_eq_right (show L≤N by omega),
        if_pos (show L≤N ∧ N<H by omega)]
      omega
    · rw [Nat.min_eq_right (show H≤N+1 by omega), Nat.min_eq_right (show L≤N+1 by omega),
        Nat.min_eq_right (show H≤N by omega), Nat.min_eq_right (show L≤N by omega),
        if_neg (show ¬(L≤N ∧ N<H) by omega), Nat.add_zero]

private theorem frequency_partial (q s w N : Nat) (hs : s<q) (hw : w≤q) (hN : N≤q) :
    count N (accepts q s w) =
      (min N (s+1) - min N (s+1-w)) + (min N q - min N (min q (s+q+1-w))) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [count, ih (by omega), band_step _ _ N (by omega), band_step _ _ N (Nat.min_le_left _ _)]
    have base :
        (if accepts q s w N then 1 else 0 : Nat) =
          (if s+1-w≤N ∧ N<s+1 then 1 else 0) +
          (if min q (s+q+1-w)≤N ∧ N<q then 1 else 0) := by
      by_cases hn : N≤s
      · have hd : (s+q-N)%q = s-N := by
          rw [show s+q-N=q+(s-N) from by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [if_neg (show ¬(min q (s+q+1-w)≤N ∧ N<q) by omega),Nat.add_zero]
        by_cases hh : s-N<w
        · rw [if_pos (show s+1-w≤N ∧ N<s+1 by omega)]
          simp [accepts,hd,hh]
        · rw [if_neg (show ¬(s+1-w≤N ∧ N<s+1) by omega)]
          simp [accepts,hd,hh]
      · have hd : (s+q-N)%q = s+q-N := Nat.mod_eq_of_lt (by omega)
        rw [if_neg (show ¬(s+1-w≤N ∧ N<s+1) by omega),Nat.zero_add]
        by_cases hh : s+q-N<w
        · rw [if_pos (show min q (s+q+1-w)≤N ∧ N<q by omega)]
          simp [accepts,hd,hh]
        · rw [if_neg (show ¬(min q (s+q+1-w)≤N ∧ N<q) by omega)]
          simp [accepts,hd,hh]
    rw [base]
    exact Nat.add_add_add_comm _ _ _ _

private theorem count_rows (N : Nat) (makeRow : Nat → Arc) (f : Arc → Bool) :
    (((originList N).map makeRow).filter f).length = count N (fun u => f (makeRow u)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    cases h : f (makeRow N) <;> simp [originList, count, h, ih]

/-- A fixed normalized residue is accepted at exactly w of the q origins, including
when the circular arc crosses zero, when w=0, and when w=q. -/
theorem exact_origin_frequency (q s w : Nat) (hs : s<q) (hw : w≤q)
    (makeRow : Nat → Arc) (origin_exact : ∀ u, (makeRow u).origin=u) :
    (((originList q).map makeRow).filter (fun a => accepts q s w a.origin)).length = w := by
  rw [count_rows]
  simp only [origin_exact]
  rw [frequency_partial q s w q hs hw (Nat.le_refl _),
    Nat.min_eq_right (show s+1≤q by omega), Nat.min_eq_right (show s+1-w≤q by omega),
    Nat.min_self q, Nat.min_eq_right (Nat.min_le_left _ _)]
  by_cases h : s+q+1-w≤q
  · rw [Nat.min_eq_right h]; omega
  · rw [Nat.min_eq_left (by omega)]; omega

/-- The full vertex incidence numerator for genuinely shifted arcs. Each free
class has two physical lifts in the supplied catalog, and the actual Boolean
arc membership is tested modulo 2p. -/
theorem shifted_vertex_incidences (p v w : Nat) (hp : 0<p) (hw : w≤2*p)
    (physical : List Nat) (hphysical : physical.length=2*v) (value : Nat → Nat)
    (makeRow : Nat → Arc) (origin_exact : ∀ u, (makeRow u).origin=u)
    (eligible : ∀ a ∈ (originList (2*p)).map makeRow,
      a.eligible = physical.filter (fun i => accepts (2*p) (value i % (2*p)) w a.origin)) :
    total (fun a => a.eligible.length) ((originList (2*p)).map makeRow) = 2*(v*w) := by
  apply terminal_vertex_incidences _ physical
    (fun u i => accepts (2*p) (value i % (2*p)) w u) v w hphysical eligible
  intro i _
  exact exact_origin_frequency _ _ _ (Nat.mod_lt _ (by omega)) hw makeRow origin_exact

end Erdos39.ArcOriginSelection
