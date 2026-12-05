import Init

namespace NegativePell
structure Q where
  x : Int
  y : Int
  deriving DecidableEq

def mul (d : Int) (u v : Q) : Q := ⟨u.x*v.x+d*u.y*v.y, u.x*v.y+u.y*v.x⟩
def norm (d : Int) (u : Q) := u.x^2-d*u.y^2
def P (a : Int) : Nat → Q
  | 0 => ⟨1,0⟩
  | n+1 => mul (a^2+1) (P a n) ⟨a,1⟩
abbrev T (a : Int) (n : Nat) := (P a n).x

theorem assoc (d : Int) (u v w : Q) : mul d (mul d u v) w=mul d u (mul d v w) := by
  cases u; cases v; cases w; unfold mul; congr 1 <;> grind only

theorem addP (a : Int) (m n : Nat) : P a (m+n)=mul (a^2+1) (P a m) (P a n) := by
  induction n with
  | zero => simp [P,mul]
  | succ n ih => rw [Nat.add_succ,P,ih,assoc]; rfl

theorem norm_mul (d : Int) (u v : Q) : norm d (mul d u v)=norm d u*norm d v := by
  unfold norm mul; grind only

theorem norm_rec (a : Int) (n : Nat) : norm (a^2+1) (P a (n+1))= -norm (a^2+1) (P a n) := by
  rw [P,norm_mul]; unfold norm; grind only

theorem norm_even (a : Int) (n : Nat) : norm (a^2+1) (P a (2*n))=1 := by
  induction n with
  | zero => simp [P,norm]
  | succ n ih => rw [show 2*(n+1)=2*n+1+1 by omega,norm_rec,norm_rec,ih]; decide

theorem norm_odd (a : Int) (n : Nat) : norm (a^2+1) (P a (2*n+1))= -1 := by
  rw [norm_rec,norm_even]

theorem cassini (d : Int) (u v : Q) :
    (mul d u v).x^2-u.x*(mul d (mul d u v) v).x= -(norm d u)*d*v.y^2 := by
  unfold mul norm; grind only

theorem trace_mul (d : Int) (u v : Q) :
    (mul d (mul d u v) v).x+norm d v*u.x=2*(mul d u v).x*v.x := by
  unfold mul norm; grind only

theorem trace_mul_index (a : Int) (b n : Nat) :
    T a (b+n+n) + norm (a^2+1) (P a n)*T a b =2*T a (b+n)*T a n := by
  change (P a (b+n+n)).x+_*(P a b).x=2*(P a (b+n)).x*(P a n).x
  rw [addP a (b+n) n,addP a b n]; exact trace_mul _ _ _

theorem double_trace (a : Int) (n : Nat) :
    T a (2*n)=2*(T a n)^2-norm (a^2+1) (P a n) := by
  have h:=trace_mul_index a 0 n
  simp [T,P] at h
  rw [show 2*n=n+n by omega]; unfold T; grind only

theorem middle_difference (a : Int) (i n : Nat)
    (h : norm (a^2+1) (P a i)= -1) :
    (T a (i+n))^2-(1+T a i*T a (i+n+n))=(T a n)^2-norm (a^2+1) (P a n)-1 := by
  have z := cassini (a^2+1) (P a i) (P a n)
  rw [h,←addP,←addP] at z
  unfold norm T; grind only

theorem trace_step (a : Int) (n : Nat) :
    T a (n+2)=2*a*T a (n+1)+T a n := by
  have h:=trace_mul_index a n 1
  have hn:=norm_odd a 0
  change norm (a^2+1) (P a 1)= -1 at hn
  rw [hn] at h; have h1 : T a 1=a := by simp [T,P,mul]
  rw [h1] at h; grind only

theorem pos (a : Int) (ha : 1≤a) (n : Nat) : 1≤T a n ∧ 1≤T a (n+1) := by
  induction n with
  | zero => simp [T,P,mul]; omega
  | succ n ih =>
      rw [show n.succ+1=n+2 by omega,trace_step]
      have h:=Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤T a (n+1) by omega)
      constructor
      · exact ih.2
      · grind

theorem growth (a : Int) (ha : 1≤a) (k : Nat) (hk : 0<k) : 2*T a k≤T a (k+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have hp:=pos a ha n
  have h:=Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤T a (n+1) by omega)
  rw [show n.succ+1=n+2 by omega,trace_step]; grind

theorem mono_step (a : Int) (ha : 1≤a) (k : Nat) : T a k≤T a (k+1) := by
  cases k with
  | zero => simp [T,P,mul]; omega
  | succ k => have h:=growth a ha (k+1) (by omega); have hp:=pos a ha k; omega

theorem mono (a : Int) (ha : 1≤a) {i j : Nat} (h : i≤j) : T a i≤T a j := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le h
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.add_succ]; exact Int.le_trans (ih (by omega)) (mono_step a ha (i+u))

end NegativePell


namespace NegativePell

theorem tooClose (w s : Int) (hw : 0≤w) (hs : 0<s)
    (hne : w^2≠s^2) (hl : 1-2*s<w^2-s^2) (hu : w^2-s^2<2*s+1) : False := by
  by_cases h : w<s
  · have p:=Int.mul_nonneg (by omega : 0≤s-1-w) (by omega : 0≤s-1+w)
    grind
  · by_cases z : w=s
    · subst w; exact hne rfl
    · have p:=Int.mul_nonneg (by omega : 0≤w-s-1) (by omega : 0≤w+s+1)
      grind

theorem scaledGap (w s L N e : Int) (hw : 0≤w) (hL : 0<L) (hs : 0<s)
    (he : L^2*N-s^2=e) (hn : e≠0) (hl : 1-2*s<e) (hu : e<2*s+1) : N≠w^2 := by
  intro h; subst N
  have p:=Int.mul_nonneg (by omega : 0≤L) hw
  apply tooClose (L*w) s p hs
  · grind only
  · grind
  · grind

theorem offSquare (u v : Int) (hu : 1≤u) (hv : 0≤v) : v^2 ≠ 4*u^2+4 := by
  intro h; apply tooClose v (2*u) hv (by omega)
  · grind only
  · grind
  · grind

theorem oddScaled (q w N : Int) (h : ∃ k:Int, q=2*k+1) : 64*N≠(4*w-q)^2 := by
  obtain ⟨k,rfl⟩:=h
  intro eq
  have id : (4*w-(2*k+1))^2=2*(8*w^2-8*w*k-4*w+2*k^2+2*k)+1 := by grind only
  omega

theorem middleGap (M N R a w : Int) (hw : 0≤w) (hm : 1≤M) (hr : 3≤R)
    (hl : R≤M+1) (ha : a=1 ∨ a=3) (id : 2*(M^2-N)=R-a)
    (pos : a<R) : N≠w^2 := by
  apply scaledGap w M 1 N (N-M^2) hw (by decide) (by omega) (by grind only)
  · omega
  · omega
  · omega

theorem firstCorrection (M L U W N w sign : Int) (hw : 0≤w)
    (hm : 2*L≤M) (hl : 1≤L) (hu : 1≤U) (hW : W=2*U^2+1)
    (hz : 2*W≤M) (hs : L^2≤M) (he : sign=1 ∨ sign= -1)
    (id : 4*N-(2*M-L)^2=2*sign*W-L^2+4-2*sign) : N≠w^2 := by
  have hLL:=Int.mul_nonneg (show 0≤L by omega) (show 0≤L by omega)
  have hL0 : 0≤L^2 := by grind only
  have hUU:=Int.mul_nonneg (show 0≤U by omega) (show 0≤U by omega)
  have hU0 : 0≤U^2 := by grind only
  have hw0 : 1≤W := by omega
  rcases he with e|e <;> subst sign
  · have z:=offSquare U L hu (by omega)
    apply scaledGap w (2*M-L) 2 N (2*W-L^2+2) hw (by decide) (by omega) (by grind only)
    · grind only
    · omega
    · omega
  · have hU := Int.mul_nonneg (by omega : 0≤U-1) (by omega : 0≤U+1)
    have hL := Int.mul_nonneg (by omega : 0≤L-1) (by omega : 0≤L+1)
    apply scaledGap w (2*M-L) 2 N (-2*W-L^2+6) hw (by decide) (by omega) (by grind only)
    · grind
    · omega
    · have : 1≤L^2 := by grind
      omega

theorem secondCorrection (M L V T W J N w e : Int) (hw : 0≤w)
    (hv : 1≤V) (hm : 34≤M) (hL : 4*L≤M) (hV : 4*V≤M)
    (hh : V^2≤M) (ht : 2*T≤M) (hW : 5*W≤T)
    (htlo : 17≤T) (hwlo : 3≤W) (hj : 0≤J ∧ J≤M)
    (he : e=1 ∨ e= -1) (hodd : e=1 → ∃ k:Int,V=2*k+1)
    (id : 64*N-(8*M-4*L-V)^2=8*e*T+28*e*W-4*J-V^2-8*e+32*(2-e)) : N≠w^2 := by
  have hs : 0<8*M-4*L-V := by omega
  have hv2 := Int.mul_nonneg (by omega : 0≤V) (by omega : 0≤V)
  have hv0 : 0≤V^2 := by grind
  rcases he with z|z <;> subst e
  · have odd := oddScaled V (2*M-L) N (hodd rfl)
    have odd' : 64*N≠(8*M-4*L-V)^2 := by grind only
    apply scaledGap w (8*M-4*L-V) 8 N (8*T+28*W-4*J-V^2+24) hw (by decide) hs (by grind only)
    · grind only
    · omega
    · omega
  · apply scaledGap w (8*M-4*L-V) 8 N (-8*T-28*W-4*J-V^2+104) hw (by decide) hs (by grind only)
    · omega
    · omega
    · omega

end NegativePell

namespace NegativePell
open NegativePell

private theorem sign_cases (a : Int) (n : Nat) :
    norm (a^2+1) (P a n)=1 ∨ norm (a^2+1) (P a n)= -1 := by
  by_cases h : n%2=0
  · left; rw [show n=2*(n/2) by omega]; exact norm_even a _
  · right; rw [show n=2*(n/2)+1 by omega]; exact norm_odd a _

private theorem sign_odd_trace (a : Int) (n : Nat) (h : norm (a^2+1) (P a n)=1) :
    ∃ k:Int,T a n=2*k+1 := by
  by_cases b : n%2=0
  · have eq : n=2*(n/2) := by omega
    have z:=double_trace a (n/2)
    rcases sign_cases a (n/2) with s|s
    · exact ⟨(T a (n/2))^2-1, by rw [←eq] at z; omega⟩
    · exact ⟨(T a (n/2))^2, by rw [←eq] at z; omega⟩
  · have z:=norm_odd a (n/2); rw [show 2*(n/2)+1=n by omega] at z; omega

private theorem double_le (a:Int) (ha:1≤a) {i j:Nat} (hi:0<i) (h:i<j) :
    2*T a i≤T a j := by
  have g:=growth a ha i hi;have m:=mono a ha (i:=i+1) (j:=j) (by omega);omega

private theorem square_le (a:Int) (ha:1≤a) {i j:Nat} (h:2*i≤j) : (T a i)^2≤T a j := by
  have z:=double_trace a i;have m:=mono a ha h;have s:=sign_cases a i;have p:=(pos a ha j).1
  rcases s with s|s <;> omega

private theorem sizes (a:Int) (ha:1≤a) (i:Nat) (s:norm (a^2+1) (P a i)= -1) :
    3≤T a (2*i) ∧ 17≤T a (4*i) ∧ 5*T a (2*i)≤T a (4*i) := by
  have b:=double_trace a i;rw [s] at b
  have p:=(pos a ha i).1
  have q:=Int.mul_nonneg (by omega : 0≤T a i-1) (by omega : 0≤T a i+1)
  have x : 3≤T a (2*i) := by grind
  have z:=double_trace a (2*i);rw [norm_even] at z
  rw [show 2*(2*i)=4*i by omega] at z
  have r:=Int.mul_nonneg (by omega : 0≤T a (2*i)-3) (by omega : 0≤2*T a (2*i)+6)
  have k:=Int.mul_nonneg (by omega : 0≤T a (2*i)-3) (by omega : 0≤2*T a (2*i)+1)
  grind

private theorem middle_id (a:Int) (i n:Nat) (s:norm (a^2+1) (P a i)= -1) :
    2*((T a (i+n))^2-(1+T a i*T a (i+n+n)))=
      T a (2*n)-(2+norm (a^2+1) (P a n)) := by
  have h:=middle_difference a i n s;have g:=double_trace a n;omega

private theorem correction_id (a:Int) (i l:Nat)
    (s:norm (a^2+1) (P a i)= -1) :
    4*(1+T a i*T a (i+(i+l)+(i+l)))-(2*T a (i+(i+l))-T a l)^2=
    2*norm (a^2+1) (P a l)*T a (2*i)-(T a l)^2+4-2*norm (a^2+1) (P a l) := by
  have k:=middle_id a i (i+l) s
  have sn : norm (a^2+1) (P a (i+l))= -norm (a^2+1) (P a l) := by rw [addP,norm_mul,s];grind only
  rw [sn] at k
  have z:=trace_mul_index a (2*i) l
  rw [show 2*i+l+l=2*(i+l) by omega,show 2*i+l=i+(i+l) by omega] at z
  grind only

private theorem next_id (a:Int) (i v:Nat)
    (s:norm (a^2+1) (P a i)= -1) :
    let l:=2*i+v
    let M:=T a (i+(i+l))
    let L:=T a l
    let V:=T a v
    let e:=norm (a^2+1) (P a v)
    let N:=1+T a i*T a (i+(i+l)+(i+l))
    64*N-(8*M-4*L-V)^2=8*e*T a (4*i)+28*e*T a (2*i)-4*T a (2*v+2*i)-V^2-8*e+32*(2-e) := by
  dsimp only
  have id:=correction_id a i (2*i+v) s
  have sn : norm (a^2+1) (P a (2*i+v))=norm (a^2+1) (P a v) := by rw [addP,norm_mul,norm_even]; grind only
  rw [sn] at id
  have z:=double_trace a (2*i+v);rw [sn] at z
  have x:=trace_mul_index a (4*i) v;have y:=trace_mul_index a (2*i) v
  rw [show 4*i+v+v=2*(2*i+v) by omega,show 4*i+v=i+(i+(2*i+v)) by omega] at x
  rw [show 2*i+v+v=2*v+2*i by omega] at y
  grind only

private theorem firstZone (a : Int) (ha : 1≤a) (i n : Nat) (_hi : 0<i) (hn : 0<n)
    (bound : n≤i) (si : norm (a^2+1) (P a i)= -1) (w:Int) (hw : 0≤w) :
    1+T a i*T a (i+n+n)≠w^2 := by
  have p:=(pos a ha (i+n)).1
  have z:=middle_id a i n si
  have m:=mono a ha (i:=2*n) (j:=i+n) (by omega)
  have s2:=sizes a ha 1 (norm_odd a 0)
  change 3≤T a 2 ∧ 17≤T a 4 ∧ 5*T a 2≤T a 4 at s2
  have low : 3≤T a (2*n) := by have q:=mono a ha (i:=2) (j:=2*n) (by omega);omega
  have strict : 2+norm (a^2+1) (P a n)<T a (2*n) := by
    by_cases h : n=1
    · subst n;have q:=norm_odd a 0;change norm (a^2+1) (P a 1)= -1 at q;omega
    · have q:=mono a ha (i:=4) (j:=2*n) (by omega)
      rcases sign_cases a n with v|v <;> omega
  apply middleGap (T a (i+n)) _ (T a (2*n)) (2+norm (a^2+1) (P a n)) w hw p low (by omega) _ z strict
  rcases sign_cases a n with v|v <;> omega

private theorem secondZone (a:Int) (ha:1≤a) (i l:Nat) (hi:0<i) (hl:0<l) (endp:l≤2*i)
    (si : norm (a^2+1) (P a i)= -1) (w:Int) (hw:0≤w) :
    1+T a i*T a (i+(i+l)+(i+l))≠w^2 := by
  have ww:=double_trace a i;rw [si] at ww
  apply firstCorrection (T a (i+(i+l))) (T a l) (T a i) (T a (2*i)) _ w
    (norm (a^2+1) (P a l)) hw
    (double_le a ha hl (by omega)) (pos a ha l).1 (pos a ha i).1 (by omega)
    (double_le a ha (by omega) (by omega)) (square_le a ha (by omega)) (sign_cases a l) (correction_id a i l si)

private theorem thirdZone (a:Int) (ha:1≤a) (i v:Nat) (hi:0<i) (hv:0<v) (endp:v≤2*i)
    (si : norm (a^2+1) (P a i)= -1) (w:Int) (hw:0≤w) :
    let l:=2*i+v
    1+T a i*T a (i+(i+l)+(i+l))≠w^2 := by
  dsimp only
  let m:=i+(i+(2*i+v))
  have ht:=sizes a ha i si
  have hT : 2*T a (4*i)≤T a m := double_le a ha (by omega) (by dsimp [m];omega)
  have g1: 2*T a (2*i+v)≤T a (2*i+v+1) := double_le a ha (by omega) (by omega)
  have g2: 2*T a (2*i+v+1)≤T a m := double_le a ha (by omega) (by dsimp [m];omega)
  have v1: 2*T a v≤T a (v+1) := double_le a ha hv (by omega)
  have v2: 2*T a (v+1)≤T a m := double_le a ha (by omega) (by dsimp [m];omega)
  apply secondCorrection (T a m) (T a (2*i+v)) (T a v) (T a (4*i)) (T a (2*i))
    (T a (2*v+2*i)) _ w (norm (a^2+1) (P a v)) hw (pos a ha v).1 (by omega) (by omega) (by omega)
    (square_le a ha (by dsimp [m];omega)) hT ht.2.2 ht.2.1 ht.1
    ⟨by have p:=(pos a ha (2*v+2*i)).1;omega, mono a ha (by dsimp [m];omega)⟩
    (sign_cases a v) (sign_odd_trace a v) (next_id a i v si)

theorem elevenfold (a:Int) (ha:1≤a) (i j : Nat) (oi:i%2=1) (oj:j%2=1) (lt:i<j) (le:j≤11*i)
    (w:Nat) : 1+T a i*T a j≠(w:Int)^2 := by
  let n:=(j-i)/2
  have eq : j=i+n+n := by dsimp [n];omega
  have si : norm (a^2+1) (P a i)= -1 := by have h:=norm_odd a (i/2);rw [show 2*(i/2)+1=i by omega] at h;exact h
  have hw : 0≤(w:Int) := by omega
  by_cases h:n≤i
  · rw [eq];exact firstZone a ha i n (by omega) (by omega) h si w hw
  by_cases k:n≤3*i
  · let l:=n-i
    have y : n=i+l := by dsimp [l];omega
    rw [eq,y];exact secondZone a ha i l (by omega) (by dsimp [l];omega) (by dsimp [l];omega) si w hw
  · let v:=n-3*i
    have y : n=i+(2*i+v) := by dsimp [v];omega
    rw [eq,y];exact thirdZone a ha i v (by omega) (by dsimp [v];omega) (by dsimp [v];omega) si w hw

#print axioms elevenfold
end NegativePell
