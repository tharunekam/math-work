import Init.Omega

namespace EighteenTightDeletion

structure Point where
  t : Int
  s : Int
  u : Int
  incoming : Int

def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | p :: rest => f p + total f rest

theorem monotone {α : Type} (points : List α) (f g : α → Int) :
    (∀ p ∈ points, f p ≤ g p) → total f points ≤ total g points := by
  induction points with
  | nil => simp [total]
  | cons a rest ih =>
    intro h
    have ha := h a (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    simp only [total]
    omega

theorem all_one {α : Type} (points : List α) (f : α → Int) :
    (∀ p ∈ points, 1 ≤ f p) →
    total f points = total (fun _ => 1) points →
    ∀ p ∈ points, f p = 1 := by
  induction points with
  | nil => simp
  | cons a rest ih =>
    intro h he
    have ha := h a (by simp)
    have hr : ∀ q ∈ rest, 1 ≤ f q :=
      fun q hq => h q (by simp [hq])
    have lower := monotone rest (fun _ => 1) f hr
    simp only [total] at he
    have top : f a = 1 := by omega
    have tail : total f rest = total (fun _ => 1) rest := by omega
    intro p hp
    rcases List.mem_cons.mp hp with hpa | hpr
    · simpa [hpa] using top
    · exact ih hr tail p hpr

theorem pair_total (points : List Point) :
    total (fun p : Point => p.t+p.s) points = total Point.t points + total Point.s points := by
  induction points with
  | nil => simp [total]
  | cons a rest ih => simp only [total]; omega

theorem upper_total (points : List Point) :
    total (fun p : Point => 7-p.t-p.u) points =
      7*total (fun _ => 1) points - total Point.t points - total Point.u points := by
  induction points with
  | nil => simp [total]
  | cons a rest ih => simp only [total]; omega

theorem four_cases (t u a : Int) (ht : t=0 ∨ t=1) (hu : u=0 ∨ u=1)
    (fork : 5*a ≤ 37-3*t-6*u) : a ≤ 7-t-u := by
  rcases ht with z | z <;> rcases hu with y | y <;> omega

theorem no_all_small_deletions (points : List Point)
    (order : total (fun _ => 1) points=18)
    (ts : total Point.t points=12) (ss : total Point.s points=6)
    (us : total Point.u points=5) (arcs : total Point.incoming points=113)
    (t_nonnegative : ∀ p ∈ points, 0≤p.t) (s_nonnegative : ∀ p ∈ points, 0≤p.s)
    (rows : ∀ p ∈ points, p.u=0 ∨ p.u=1)
    (fork : ∀ p ∈ points, 5*p.incoming ≤ 36-2*p.t+p.s-6*p.u)
    (small : ∀ p ∈ points, 1≤p.t+p.s) : False := by
  have eq : total (fun p : Point => p.t+p.s) points = total (fun _ => 1) points := by
    have add := pair_total points
    omega
  have unit := all_one points (fun p : Point => p.t+p.s) small eq
  have bounds : ∀ p ∈ points, p.incoming ≤ 7-p.t-p.u := by
    intro p hp
    have v := unit p hp
    have t := t_nonnegative p hp
    have s := s_nonnegative p hp
    have ft := fork p hp
    apply four_cases p.t p.u p.incoming
    · omega
    · exact rows p hp
    · omega
  have inc := monotone points Point.incoming (fun p : Point => 7-p.t-p.u) bounds
  rw [arcs, upper_total, order, ts, us] at inc
  omega

theorem no_405 (u a r h : Int) (hu : 0≤u) (hr : 0≤r) (hh : 0≤h)
    (all_arcs : 17 ≤ 6+u+a) (incident : 79+h=121-6*u-5*a-r) : False := by omega

end EighteenTightDeletion
