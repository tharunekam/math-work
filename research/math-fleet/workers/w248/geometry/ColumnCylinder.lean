prelude
import Init.Omega
import Init.RCases
import Init.Classical
import Init.Data.Fin.Basic

namespace CayleyGrowth.ColumnCylinder

def expanded (n v : Nat) : Nat := if v = 0 then 0 else min n (v+2)

def row (n x y z : Nat) : Nat := max (expanded n x) (max y z) - x

def exterior (n a b c d : Nat) : Nat :=
  row n a b d + row n b a c + row n c b d + row n d a c

def holes (x y z : Nat) : Nat := max (min 2 x) (max (x-y) (x-z))

def holeExterior (a b c d : Nat) : Nat :=
  holes a b d + holes b a c + holes c b d + holes d a c

private theorem neighbor (n x y z : Nat) :
    y ≤ x + row n x y z ∧ z ≤ x + row n x y z := by
  unfold row
  omega

private theorem ordinary (n x y z : Nat) (hx : 0 < x) (hn : x+2 ≤ n) :
    2 ≤ row n x y z := by
  unfold row expanded
  rw [if_neg (by omega : ¬ x=0)]
  omega

private theorem complement (n x y z : Nat) (hx : 0 < x)
    (bx : x ≤ n) (byy : y ≤ n) (bz : z ≤ n) :
    row n x y z = holes (n-x) (n-y) (n-z) := by
  unfold row expanded holes
  rw [if_neg (by omega : ¬ x=0)]
  omega

private theorem small_expanded (n x : Nat) (hn : 10 ≤ n) (hx : x ≤ 8) :
    expanded n x = expanded 10 x := by
  unfold expanded
  split <;> omega

private theorem small_exterior (n a b c d : Nat) (hn : 10 ≤ n)
    (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8) :
    exterior n a b c d = exterior 10 a b c d := by
  unfold exterior row
  rw [small_expanded n a hn ha, small_expanded n b hn hb,
    small_expanded n c hn hc, small_expanded n d hn hd]

private theorem local_low (x y z : Fin 9) :
    x.val = 0 ∨ 2 ≤ row 10 x.val y.val z.val := by
  by_cases hx : x.val = 0
  · exact Or.inl hx
  · exact Or.inr (ordinary 10 x.val y.val z.val (by omega) (by omega))

set_option maxHeartbeats 4000000 in
theorem low_table (a b c d : Fin 9) :
    (6 ≤ a.val+b.val+c.val+d.val →
      8 ≤ exterior 10 a.val b.val c.val d.val) ∧
    (a.val+b.val+c.val+d.val ≤ 8 →
      a.val+b.val+c.val+d.val ≤ exterior 10 a.val b.val c.val d.val) := by
  unfold exterior
  have na := neighbor 10 a.val b.val d.val
  have nb := neighbor 10 b.val a.val c.val
  have nc := neighbor 10 c.val b.val d.val
  have nd := neighbor 10 d.val a.val c.val
  rcases local_low a b d with ha | ha <;>
    rcases local_low b a c with hb | hb <;>
    rcases local_low c b d with hc | hc <;>
    rcases local_low d a c with hd | hd <;> constructor <;> intro h <;> omega

private theorem local_high (x y z : Nat) :
    (2 ≤ holes x y z ∨ x ≤ holes x y z) ∧
    x ≤ y + holes x y z ∧ x ≤ z + holes x y z := by
  unfold holes
  omega

set_option maxHeartbeats 4000000 in
theorem high_table (a b c d : Fin 9) (total : 13 ≤ a.val+b.val+c.val+d.val) :
    8 ≤ holeExterior a.val b.val c.val d.val := by
  unfold holeExterior
  obtain ⟨aa, na⟩ := local_high a.val b.val d.val
  obtain ⟨bb, nb⟩ := local_high b.val a.val c.val
  obtain ⟨cc, nc⟩ := local_high c.val b.val d.val
  obtain ⟨dd, nd⟩ := local_high d.val a.val c.val
  rcases aa with aa | aa <;> rcases bb with bb | bb <;>
    rcases cc with cc | cc <;> rcases dd with dd | dd <;> omega

theorem sparse (n a b c d : Nat) (hn : 10 ≤ n) (hk : a+b+c+d ≤ 8) :
    a+b+c+d ≤ exterior n a b c d := by
  rw [small_exterior n a b c d hn (by omega) (by omega) (by omega) (by omega)]
  exact (low_table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩).2 hk

theorem interior (n a b c d : Nat) (hn : 10 ≤ n)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n)
    (hk : 6 ≤ a+b+c+d) (hu : a+b+c+d+13 ≤ 4*n) :
    8 ≤ exterior n a b c d := by
  apply Classical.byContradiction
  intro h
  have hnA := neighbor n a b d
  have hnB := neighbor n b a c
  have hnC := neighbor n c b d
  have hnD := neighbor n d a c
  have limit : row n a b d + row n b a c + row n c b d + row n d a c ≤ 7 := by
    unfold exterior at h
    omega
  by_cases hz : a=0 ∨ b=0 ∨ c=0 ∨ d=0
  · have bounds : a≤8 ∧ b≤8 ∧ c≤8 ∧ d≤8 := by omega
    have sm := small_exterior n a b c d hn bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2
    have q := (low_table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩).1 hk
    omega
  · by_cases ordinaryRows : a+2≤n ∧ b+2≤n ∧ c+2≤n ∧ d+2≤n
    · have a2 := ordinary n a b d (by omega) ordinaryRows.1
      have b2 := ordinary n b a c (by omega) ordinaryRows.2.1
      have c2 := ordinary n c b d (by omega) ordinaryRows.2.2.1
      have d2 := ordinary n d a c (by omega) ordinaryRows.2.2.2
      omega
    · have bounds : n-a≤8 ∧ n-b≤8 ∧ n-c≤8 ∧ n-d≤8 := by omega
      have hq : 13≤(n-a)+(n-b)+(n-c)+(n-d) := by omega
      have t := high_table ⟨n-a,by omega⟩ ⟨n-b,by omega⟩ ⟨n-c,by omega⟩ ⟨n-d,by omega⟩ hq
      unfold holeExterior at t
      rw [complement n a b d (by omega) ha hb hd, complement n b a c (by omega) hb ha hc,
        complement n c b d (by omega) hc hb hd, complement n d a c (by omega) hd ha hc] at limit
      omega

theorem paired_difference (a b : Nat) (ha : 0 < a) (gap : a+2 ≤ b)
    (n : Nat) (hn : b+2 ≤ n) :
    exterior n a b a b + 2*a = 2*b+4 := by
  unfold exterior row expanded
  rw [if_neg (by omega : ¬a=0), if_neg (by omega : ¬b=0)]
  omega

#print axioms low_table
#print axioms high_table
#print axioms sparse
#print axioms interior
#print axioms paired_difference

end CayleyGrowth.ColumnCylinder
