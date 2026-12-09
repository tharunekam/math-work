import PureSevenGrid

namespace A154258.RankedGrid
open A154258.PureGrid

structure Tables where
  size : Nat
  value : Nat → Nat
  labelRank : Nat → Nat → Nat
  left : Nat → Nat
  stop : Nat → Nat
  pivot : Nat → Nat → Nat
  cut : Nat → Nat → Nat

def covers (t : Tables) (lo hi l r : Nat) : Bool :=
  decide (l ≤ r ∧ r ≤ t.size ∧ (l = 0 ∨ t.value (l-1) < lo) ∧ (r = t.size ∨ hi < t.value r))

def edge (t : Tables) (i : Nat) : Bool :=
  decide (i+1 < t.size → t.value i ≤ t.value (i+1))

def label (t : Tables) (ph i j : Nat) : Bool :=
  !allowed ph i j || decide (t.labelRank i j < t.size ∧ t.value (t.labelRank i j) = grid i j)

def pair (t : Tables) (i d : Nat) : Bool :=
  let q := t.pivot i d
  let c := t.cut i d
  let m := interpolate (t.value i) (t.value (t.left i + d)) q
  decide (1 ≤ q ∧ q ≤ 3) && covers t (m-8) (m+8) c c

def row (t : Tables) (i : Nat) : Bool :=
  covers t (t.value i + 299992) (t.value i + 486008) (t.left i) (t.stop i) &&
  (List.range (t.stop i-t.left i)).all (pair t i)

private theorem monotone {t : Tables} (edges : ∀ i, i<t.size → edge t i = true)
    {i j : Nat} (ij : i≤j) (bound : j<t.size) : t.value i ≤ t.value j := by
  induction j with
  | zero =>
    have h : i=0 := by omega
    rw [h]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases equal : i=j+1
    · subst i; exact Nat.le_refl _
    · have e : j+1<t.size → t.value j ≤ t.value (j+1) := of_decide_eq_true (edges j (by omega))
      exact Nat.le_trans (ih (by omega) (by omega)) (e bound)

private theorem inside {t : Tables} (edges : ∀ i, i<t.size → edge t i = true)
    {l r lo hi j : Nat} (cert : covers t lo hi l r = true) (hj : j<t.size)
    (low : lo≤t.value j) (high : t.value j≤hi) : l≤j ∧ j<r := by
  have ⟨lr,rn,left,right⟩ : l≤r ∧ r≤t.size ∧
      (l=0 ∨ t.value (l-1)<lo) ∧ (r=t.size ∨ hi<t.value r) := of_decide_eq_true cert
  constructor
  · apply Classical.byContradiction
    intro bad
    rcases left with h|h
    · omega
    · have order := monotone edges (i:=j) (j:=l-1) (by omega) (by omega)
      omega
  · apply Classical.byContradiction
    intro bad
    rcases right with h|h
    · omega
    · have order := monotone edges (i:=r) (j:=j) (by omega) hj
      omega

private theorem member {t : Tables} {ph x : Nat}
    (labels : ∀ i j : Fin 300, label t ph i.val j.val = true) (point : GridPoint ph x) :
    ∃ k, k<t.size ∧ t.value k=x := by
  obtain ⟨i,j,allowedAt,rfl⟩ := point
  have check := labels i j
  simp only [label,allowedAt,Bool.not_true,Bool.false_or,decide_eq_true_eq] at check
  exact ⟨_,check⟩

theorem excludes {t : Tables} {ph : Nat}
    (edges : ∀ i, i<t.size → edge t i = true)
    (rows : ∀ i, i<t.size → row t i = true)
    (labels : ∀ i j : Fin 300, label t ph i.val j.val = true)
    {y z u v w : Nat} (ay : GridPoint ph y) (az : GridPoint ph z) (au : GridPoint ph u)
    (av : GridPoint ph v) (aw : GridPoint ph w) (lo : y+299992≤z) (hi : z≤y+486008)
    (a : Within y z 1 u) (b : Within y z 2 v) (c : Within y z 3 w) : False := by
  obtain ⟨i,hi0,rfl⟩ := member labels ay
  obtain ⟨j,hj,rfl⟩ := member labels az
  obtain ⟨k,hk,rfl⟩ := member labels au
  obtain ⟨l,hl,rfl⟩ := member labels av
  obtain ⟨m,hm,rfl⟩ := member labels aw
  have rr := rows i hi0
  simp only [row,Bool.and_eq_true] at rr
  obtain ⟨jl,jr⟩ := inside edges rr.1 hj lo hi
  let d := j-t.left i
  have hd : d<t.stop i-t.left i := by dsimp [d]; omega
  have eq : t.left i+d=j := by dsimp [d]; omega
  have hit := (List.all_eq_true.mp rr.2) d (List.mem_range.mpr hd)
  have both := hit
  simp only [pair,Bool.and_eq_true] at both
  have limits : 1≤t.pivot i d ∧ t.pivot i d≤3 := of_decide_eq_true both.1
  have hole : covers t (interpolate (t.value i) (t.value j) (t.pivot i d)-8)
      (interpolate (t.value i) (t.value j) (t.pivot i d)+8) (t.cut i d) (t.cut i d) = true := by
    simpa only [eq] using both.2
  obtain one | two | three : t.pivot i d=1 ∨ t.pivot i d=2 ∨ t.pivot i d=3 := by omega
  · rw [one] at hole
    have empty := inside edges hole hk a.1 a.2
    omega
  · rw [two] at hole
    have empty := inside edges hole hl b.1 b.2
    omega
  · rw [three] at hole
    have empty := inside edges hole hm c.1 c.2
    omega

#print axioms excludes
end A154258.RankedGrid
