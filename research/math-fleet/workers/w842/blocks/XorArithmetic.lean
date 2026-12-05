import Init

namespace EricksonXorArithmetic

def Realizable (k : Nat) : Prop :=
  ∃ n a b e d : Nat, 4*a+6*b+7*e+8*d ≤ n ∧ k+3*a+8*b+14*e+21*d = n*(n-1)/2

def Realizable3 (k : Nat) : Prop :=
  ∃ n a b d : Nat, 4*a+6*b+8*d ≤ n ∧ k+3*a+8*b+21*d = n*(n-1)/2

def bad : List Nat := [2,4,5,8,9,11,16,17,19,23,26,27,29,32,35,40,43,46,48,51,53,59,65,68,71,73,79,86,87,90,95,110,113,123,135,138,156,164,177,192,205]

def forbidden : List Nat := [3,4,5,6,7,9,10,11,12,13,17,18,19,20,21,24,25,27,28,29,30,31,33,34,36,37,41,42,44,45,47,48,49,50,52,53,54,55,60,61,66,67,69,70,72,73,74,75,80,81,87,88,89,91,92,96,97,111,112,114,115,124,125,136,137,139,140,157,158,165,166,178,179,193,194,206,207]

theorem three_into_four {k : Nat} (h : Realizable3 k) : Realizable k := by
  obtain ⟨n,a,b,d,cap,total⟩ := h
  exact ⟨n,a,b,0,d,by omega,by omega⟩

private theorem tri_increment (n : Nat) :
    (n+1)*((n+1)-1)/2 = n*(n-1)/2+n := by
  have prod : (n+1)*n=n*(n-1)+2*n := by
    cases n with
    | zero => decide
    | succ n => simp [Nat.succ_mul,Nat.mul_succ]; omega
  rw [Nat.add_sub_cancel,prod]
  omega

private theorem next_triangle (k : Nat) :
    ∃ n r : Nat, 1 ≤ n ∧ r < n ∧ k+r=n*(n-1)/2 := by
  induction k with
  | zero => exact ⟨1,0,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨n,r,pos,below,eq⟩ := ih
    by_cases zero : r=0
    · refine ⟨n+1,n-1,by omega,by omega,?_⟩
      rw [tri_increment]
      omega
    · exact ⟨n,r-1,pos,by omega,by omega⟩

/-- Normalizing the 8-deficit count modulo 3 and the 3-deficit count modulo
7 controls the number of vertices lost to both remainders. -/
private theorem deficit_witness {r n : Nat} (large : 14 ≤ r) (room : 8*r+484 ≤ 21*n) :
    ∃ a b d : Nat, 4*a+6*b+8*d ≤ n ∧ r=3*a+8*b+21*d := by
  let b := (2*r)%3
  let t := (r-8*b)/3
  let a := t%7
  let d := t/7
  have hb : b < 3 := by dsimp [b]; omega
  have ha : a < 7 := by dsimp [a]; omega
  have valid : r = 3*a+8*b+21*d := by
    dsimp [a,b,t,d]
    omega
  exact ⟨a,b,d,by omega,valid⟩

theorem large_three (k : Nat) (high : 904 ≤ k) : Realizable3 k := by
  obtain ⟨n,r,_,below,eq⟩ := next_triangle k
  have nlarge : 44 ≤ n := by
    apply Classical.byContradiction
    intro h
    have top := Nat.mul_le_mul (show n ≤ 43 by omega) (show n-1 ≤ 42 by omega)
    change n*(n-1) ≤ 1806 at top
    omega
  by_cases near : 14 ≤ r
  · obtain ⟨a,b,d,cap,form⟩ := deficit_witness near (show 8*r+484 ≤ 21*n by omega)
    exact ⟨n,a,b,d,cap,by omega⟩
  · have inc := tri_increment n
    obtain ⟨a,b,d,cap,form⟩ := deficit_witness (show 14 ≤ r+n by omega)
      (show 8*(r+n)+484 ≤ 21*(n+1) by omega)
    exact ⟨n+1,a,b,d,cap,by omega⟩

end EricksonXorArithmetic
