import Init
namespace SixInputs.DoubleBounds

def A (a b c : Int) := a*b*c
def B (a b c : Int) := a*b+a*c+b*c
def C (a b c : Int) := a+b+c
def F (a b c u : Int) := (1+a*u)*(1+b*u)*(1+c*u)
def N (a b c u : Int) :=
  (A a b c)^2*u^4-2*A a b c*C a b c*u^2-8*A a b c*u+(C a b c)^2-4*B a b c

theorem sq (a : Int) : 0≤a^2 := by
  by_cases h : 0≤a
  · have := Int.mul_nonneg h h; grind
  · have := Int.mul_nonneg (show 0≤ -a by omega) (show 0≤ -a by omega); grind

theorem ordinary_bounds (a b c u v : Int)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hu : 0<u)
    (H : 4*A a b c*F a b c u*v=N a b c u) :
    4*v<u ∧ A a b c*(u-4*v)<B a b c := by
  let K := A a b c
  let J := B a b c
  let S := C a b c
  let f := F a b c u
  have hb : 0<b := by omega
  have hc : 0<c := by omega
  have ab := Int.mul_pos ha hb
  have ac := Int.mul_pos ha hc
  have bc := Int.mul_pos hb hc
  have kpos : 0<K := Int.mul_pos ab hc
  have jpos : 0<J := by dsimp [J,B]; omega
  have spos : 0<S := by dsimp [S,C]; omega
  have fpos : 0<f := by
    have au := Int.mul_pos ha hu
    have bu := Int.mul_pos hb hu
    have cu := Int.mul_pos hc hu
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have u2 : 0<u^2 := by have := Int.mul_pos hu hu; grind
  have u3 : 0<u^3 := by have := Int.mul_pos u2 hu; grind
  have ka : a≤K := by
    have t:=Int.mul_le_mul_of_nonneg_left (show 1≤b*c by omega) (Int.le_of_lt ha)
    dsimp [K,A]; grind
  have kb : b≤K := by
    have t:=Int.mul_le_mul_of_nonneg_left (show 1≤a*c by omega) (Int.le_of_lt hb)
    dsimp [K,A]; grind
  have kc : c≤K := by
    have t:=Int.mul_le_mul_of_nonneg_left (show 1≤a*b by omega) (Int.le_of_lt hc)
    dsimp [K,A]; grind
  have big : S≤3*K := by dsimp [S,C]; omega
  have sqbound : S^2≤3*K*S*u^2 := by
    have m:=Int.mul_le_mul_of_nonneg_right big (Int.le_of_lt spos)
    have t:=Int.mul_le_mul_of_nonneg_left (show 1≤u^2 by omega)
      (show 0≤3*K*S by have := Int.mul_pos kpos spos; grind)
    grind
  have lpos : 0 < K*f*(u-4*v) := by
    have ident : K*f*(u-4*v)=K*J*u^3+3*K*S*u^2+9*K*u+4*J-S^2 := by
      dsimp [K,J,S,f]
      simp only [N,A,B,C,F] at H ⊢
      grind
    have p1:=Int.mul_pos (Int.mul_pos kpos jpos) u3
    have p2:=Int.mul_pos kpos hu
    grind
  have first : 4*v<u := by
    by_cases h:4*v<u
    · exact h
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (Int.mul_pos kpos fpos)) (show u-4*v≤0 by omega)
      omega
  have p1 : 0≤J^2-3*K*S := by
    have p:=sq (a*b-a*c)
    have q:=sq (a*b-b*c)
    have r:=sq (a*c-b*c)
    dsimp [J,K,S,A,B,C]
    grind
  have p2 : 0≤J*S-9*K := by
    have p:=Int.mul_nonneg (Int.le_of_lt ha) (sq (b-c))
    have q:=Int.mul_nonneg (Int.le_of_lt hb) (sq (a-c))
    have r:=Int.mul_nonneg (Int.le_of_lt hc) (sq (a-b))
    dsimp [J,K,S,A,B,C]
    grind
  have p3 : 0<S^2-3*J := by
    have p:=Int.mul_pos (show 0<b-a by omega) (show 0<b-a by omega)
    have q:=sq (a-c)
    have r:=sq (b-c)
    dsimp [J,S,B,C]
    grind
  have ident : f*(J-K*(u-4*v))=(J^2-3*K*S)*u^2+(J*S-9*K)*u+(S^2-3*J) := by
    dsimp [K,J,S,f]
    simp only [N,A,B,C,F] at H ⊢
    grind
  have lhs : 0<f*(J-K*(u-4*v)) := by
    have v1:=Int.mul_nonneg p1 (Int.le_of_lt u2)
    have v2:=Int.mul_nonneg p2 (Int.le_of_lt hu)
    omega
  refine ⟨first,?_⟩
  by_cases h:K*(u-4*v)<J
  · exact h
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt fpos) (show J-K*(u-4*v)≤0 by omega)
    omega

theorem large_b_impossible (b c u : Int) (hu : 5≤u) (hb : 5*u≤b) (hc : b≤c)
    (H : (u-1)*A 1 b c*F 1 b c u=N 1 b c u) : False := by
  have bp : 0<b := by omega
  have cp : 0<c := by omega
  have up : 0<u := by omega
  have bc := Int.mul_pos bp cp
  have bs := Int.mul_le_mul_of_nonneg_left (show 5*u≤c by omega) (Int.le_of_lt bp)
  have cs := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt cp)
  have aux := Int.mul_le_mul_of_nonneg_left (show 2≤u by omega) (show 0≤b+c by omega)
  have sizebc := Int.mul_le_mul_of_nonneg_left (show 25≤c by omega) (Int.le_of_lt bp)
  have Y : (b+c)*(u+2)+3 < b*c := by grind
  have u2 : 0<u^2 := by have := Int.mul_pos up up; grind
  have neg1 := Int.mul_neg_of_pos_of_neg (Int.mul_pos bc u2)
    (show (b+c)*(u+2)+3-b*c<0 by omega)
  have neg2 := Int.mul_neg_of_pos_of_neg (Int.mul_pos bc up) (show 8-b-c<0 by omega)
  have pbc := Int.mul_nonneg (show 0≤b-4 by omega) (show 0≤c-4 by omega)
  have dif:=sq (b-c)
  simp only [N,A,B,C,F] at H
  grind

#print axioms ordinary_bounds
#print axioms large_b_impossible
end SixInputs.DoubleBounds
