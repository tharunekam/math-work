module
prelude
public import ListTripleBridge
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.FiniteAffineResidue
open ListTripleBridge

private theorem sum_affine (q r : Nat) (xs : List Nat) :
    (xs.map (fun x => q*x+r)).sum = q*xs.sum + xs.length*r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_add, Nat.succ_mul]
    omega

/-- Restrict an ordinary B₃ set to an affine sublattice and remove its scale. -/
theorem pullback {P Q : Nat → Prop} (q r : Nat) (positive : 0<q)
    (original : Unique P) (support : ∀x,Q x → P (q*x+r)) : Unique Q := by
  intro xs ys hx hy lx ly sums
  let f := fun x : Nat => q*x+r
  have supported (xs : List Nat) (hx : ∀x,x∈xs → Q x) :
      ∀y,y∈xs.map f → P y := by
    intro y hy
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hy
    exact support x (hx x mem)
  have p := original (xs.map f) (ys.map f) (supported xs hx) (supported ys hy)
    (by simpa using lx) (by simpa using ly)
    (by change (xs.map (fun x => q*x+r)).sum=(ys.map (fun x => q*x+r)).sum
        rw [sum_affine, sum_affine, lx, ly, sums])
  let undo := fun y : Nat => (y-r)/q
  have cancel (xs : List Nat) : (xs.map f).map undo=xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, ih, f, undo, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ positive]
  have result := p.map undo
  rwa [cancel, cancel] at result

private theorem spacing (pos : Nat → Nat) (incr : ∀j,pos j<pos (j+1))
    (i d : Nat) : pos i+d≤pos (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step := incr (i+d)
    have idx : i+(d+1)=(i+d)+1 := by omega
    rw [idx]
    omega

/-- An increasing list of positions ending by rank m+k skips at most k sites
before any of its first m positions. Ranks of the chosen class start at one. -/
theorem rank_bound (pos : Nat → Nat) (incr : ∀j,pos j<pos (j+1))
    (m k : Nat) (last : pos m≤m+k) (i : Nat) (hi : i≤m) : pos i≤i+k := by
  have g := spacing pos incr i (m-i)
  have e : i+(m-i)=m := by omega
  rw [e] at g
  omega

/-- A budget applies to finite positive-rank B₃ arrays and only uses the
interval through m. This permits a genuine finite residue restriction. -/
def OffsetAt (L S t : Nat) : Prop :=
  ∀ b : Nat → Nat,
    (∀i j,0<i → i≤t*L → 0<j → j≤t*L → b i=b j → i=j) →
    Unique (fun x => ∃i,0<i ∧ i≤t*L ∧ b i=x) →
    ∃i,0<i ∧ i≤t*L ∧ (i+t*S)^3<b i

/-- Every actual residue subsequence pays the certified rank displacement.
The ambient diameter cap is allowed to use the same q as the residue scale. -/
theorem omitted (P : Nat → Prop) (a pos : Nat → Nat) (q r origin m k L S t : Nat)
    (qpos : 0<q) (grid : OffsetAt L S t) (fit : t*L≤m)
    (unique : Unique P) (sites : ∀ j,0<j → j≤m+k → P (a j))
    (inject : ∀ i j,0<i → i≤m+k → 0<j → j≤m+k → a i=a j → i=j)
    (incr : ∀j,pos j<pos (j+1)) (last : pos m≤m+k)
    (height : ∀ j,0<j → j≤m+k → a j≤q*j^3+origin)
    (above : ∀i,0<i → i≤m → origin≤a (pos i))
    (same : ∀i,0<i → i≤m → (a (pos i)-origin)%q=r) : t*S<k := by
  let b := fun i => (a (pos i)-origin)/q
  have within (i : Nat) (lo : 0<i) (hi : i≤m) : 0<pos i ∧ pos i≤m+k := by
    have h := rank_bound pos incr m k last i hi
    have st := incr (i-1)
    have e : i-1+1=i := by omega
    rw [e] at st
    omega
  have affine (i : Nat) (lo : 0<i) (hi : i≤m) : q*b i+(r+origin)=a (pos i) := by
    have lift := Nat.mod_add_div (a (pos i)-origin) q
    rw [same i lo hi] at lift
    have base := above i lo hi
    dsimp [b]
    omega
  have pos_inj {i j : Nat} (eq : pos i=pos j) : i=j := by
    cases Nat.le_total i j with
    | inl le =>
      have spaced := spacing pos incr i (j-i)
      rw [show i+(j-i)=j by omega] at spaced
      omega
    | inr le =>
      have spaced := spacing pos incr j (i-j)
      rw [show j+(i-j)=i by omega] at spaced
      omega
  have binj (i j : Nat) (il : 0<i) (ih : i≤t*L) (jl : 0<j) (jh : j≤t*L)
      (eq : b i=b j) : i=j := by
    have hi := Nat.le_trans ih fit
    have hj := Nat.le_trans jh fit
    have pi := within i il hi
    have pj := within j jl hj
    apply pos_inj
    apply inject _ _ pi.1 pi.2 pj.1 pj.2
    rw [← affine i il hi, ← affine j jl hj, eq]
  have bu : Unique (fun x => ∃i,0<i ∧ i≤t*L ∧ b i=x) := by
    apply pullback q (r+origin) qpos unique
    intro x hx
    obtain ⟨i,lo,hi,rfl⟩ := hx
    have upper := Nat.le_trans hi fit
    rw [affine i lo upper]
    have w := within i lo upper
    exact sites _ w.1 w.2
  obtain ⟨i,il,ih,spike⟩ := grid b binj bu
  have upper := Nat.le_trans ih fit
  have w := within i il upper
  have cap := height _ w.1 w.2
  rw [← affine i il upper] at cap
  have paid : b i≤(pos i)^3 := Nat.le_of_mul_le_mul_left (by omega : q*b i≤q*(pos i)^3) qpos
  have rank := rank_bound pos incr m k last i upper
  cases Nat.lt_or_ge (t*S) k with
  | inl good => exact good
  | inr bad =>
    have le := Nat.add_le_add_left bad i
    have bound := Nat.pow_le_pow_left (Nat.le_trans rank le) 3
    omega

end Erdos41.FiniteAffineResidue
#print axioms Erdos41.FiniteAffineResidue.pullback
#print axioms Erdos41.FiniteAffineResidue.rank_bound
#print axioms Erdos41.FiniteAffineResidue.omitted
