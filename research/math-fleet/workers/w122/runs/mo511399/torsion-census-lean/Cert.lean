import Init

namespace MO511399.Census
abbrev Poly := List Int

def ev (p : Poly) (x : Int) : Int :=
  match p with
  | [] => 0
  | a::q => a+x*ev q x

def padd : Poly → Poly → Poly
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::padd p q

def scale (a : Int) : Poly → Poly
  | [] => []
  | b::q => (a*b)::scale a q

def shift : Poly → Poly
  | [] => []
  | a::p => 0::a::p

def pmul (p q : Poly) : Poly :=
  match p with
  | [] => []
  | d::s => padd (scale d q) (shift (pmul s q))

theorem ev_add (p q : Poly) (x : Int) : ev (padd p q) x=ev p x+ev q x := by
  induction p generalizing q with
  | nil => simp [padd,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [padd,ev]
    | cons b q => simp only [padd,ev,ih]; grind

theorem ev_scale (a x : Int) (p : Poly) : ev (scale a p) x=a*ev p x := by
  induction p with
  | nil => simp [scale,ev]
  | cons d q ih =>
    change a*d+x*ev (scale a q) x=a*(d+x*ev q x)
    rw [ih]
    grind

theorem ev_shift (p : Poly) (x : Int) : ev (shift p) x=x*ev p x := by
  cases p <;> simp [shift,ev]

theorem ev_mul (p q : Poly) (x : Int) : ev (pmul p q) x=ev p x*ev q x := by
  induction p with
  | nil => simp [pmul,ev]
  | cons a p ih => simp only [pmul,ev_add,ev_scale,ev_shift,ih,ev]; grind

inductive E where
 | val (n : Int)
 | var
 | add (x y : E)
 | mul (x y : E)
deriving Inhabited

instance : OfNat E n where ofNat := .val (Int.ofNat n)
instance : Add E where add := E.add
instance : Mul E where mul := E.mul
instance : Sub E where sub a b := a + (E.val (-1))*b

def expr (a₀ b₀ x₀ o : Nat) : E := Id.run do
  let a := E.val (Int.ofNat a₀)
  let b := E.val (Int.ofNat b₀)
  let x := E.val (Int.ofNat x₀)
  let c := E.var
  let A := a*b*c
  let B := a*b+(a+b)*c
  let C := a+b+c
  let F := A*x*x*x+B*x*x+C*x+1
  let N := A*A*x*x*x*x-2*A*C*x*x-8*A*x+C*C-4*B
  let D := 4*A*F
  if o=0 then return 3*A*A*N*N*N*N +4*A*B*N*N*N*D+6*A*C*N*N*D*D+
                     12*A*N*D*D*D+(4*B-C*C)*D*D*D*D
  let (i,j,k) := if o=1 then (a,b,c) else if o=2 then (b,a,c) else (c,a,b)
  return A*N*N+2*j*k*N*D+(j+k-i)*D*D

def evalE (x : Int) : E → Int
  | .val v => v
  | .var => x
  | .add a b => evalE x a +evalE x b
  | .mul a b => evalE x a *evalE x b

def coeffs : E → Poly
  | .val v => [v]
  | .var => [0,1]
  | .add a b => padd (coeffs a) (coeffs b)
  | .mul a b => pmul (coeffs a) (coeffs b)

theorem ev_expr (e : E) (c : Int) : ev (coeffs e) c=evalE c e := by
  induction e with
  | val v => simp [ev,coeffs,evalE]
  | var => simp [ev,coeffs,evalE]
  | add a b ha hb => simp [coeffs,ev_add,ha,hb,evalE]
  | mul a b ha hb => simp [coeffs,ev_mul,ha,hb,evalE]

def key (a b x o : Nat) := (((a*100+b)*5+x)*4+o)
def exception (a b x o c : Nat) : Prop :=
  (a=1 ∧ b=4 ∧ x=1 ∧ o=0 ∧ c=9) ∨ (a=3 ∧ b=8 ∧ x=1 ∧ o=3 ∧ c=35)
instance (a b x o c : Nat) : Decidable (exception a b x o c) := by
  unfold exception; infer_instance

structure Factor where
  p : Poly
  m : Nat
deriving Inhabited
structure Row where
  a : Nat
  b : Nat
  x : Nat
  o : Nat
  d : Int
  factors : List Factor
deriving Inhabited

def prod (d : Int) : List Factor → Poly
  | [] => [d]
  | f::fs => pmul f.p (prod d fs)

def expectedRoot (s : Row) : Nat :=
  if s.a=1 ∧ s.b=4 ∧ s.x=1 ∧ s.o=0 then 9 else 35

def checkFac (s : Row) (f : Factor) : Bool :=
  match f.p with
  | [d,e] =>
    decide (e≠0 ∧ (d%e≠0 ∨ (0<e ∧ 0<d+e*((s.b:Int)+1)) ∨
      (e<0 ∧ d+e*((s.b:Int)+1)<0) ∨
      (d+e*(expectedRoot s:Int)=0 ∧ exception s.a s.b s.x s.o (expectedRoot s))))
  | p => f.m>0 && (List.range f.m).all (fun i => ev p (Int.ofNat i) % (f.m:Int) != 0)

def checkRow (s : Row) : Bool :=
  s.d != 0 && coeffs (expr s.a s.b s.x s.o) == prod s.d s.factors && s.factors.all (checkFac s)

theorem eval_mod (p : Poly) (c : Nat) (m : Nat) :
    ev p (Int.ofNat c) % (m:Int) = ev p (Int.ofNat (c%m)) % (m:Int) := by
  induction p with
  | nil => simp [ev]
  | cons d p ih =>
    change (d+(c:Int)*ev p (Int.ofNat c)) % (m:Int) =
           (d+((c%m:Nat):Int)*ev p (Int.ofNat (c%m))) % (m:Int)
    rw [Int.add_emod,Int.mul_emod,ih]
    rw [Int.add_emod d (((c%m:Nat):Int)*ev p (Int.ofNat (c%m))) (m:Int),
        Int.mul_emod ((c%m:Nat):Int) (ev p (Int.ofNat (c%m))) (m:Int),
        Int.natCast_emod,Int.emod_emod]

theorem fac_sound (s : Row) (f : Factor) (c : Nat) (hc : s.b<c) (hf : checkFac s f=true)
    (hz : ev f.p (c:Int)=0) : exception s.a s.b s.x s.o c := by
  unfold checkFac at hf
  split at hf
  next d e he =>
    rw [he] at hz
    simp [ev] at hz
    simp only [decide_eq_true_eq] at hf
    obtain ⟨hn,hm|hp|hq|h⟩ := hf
    · have hd : e ∣ d := ⟨-(c:Int),by grind⟩
      exact False.elim (hm (Int.emod_eq_zero_of_dvd hd))
    · have h := Int.mul_nonneg (Int.le_of_lt hp.1) (show 0≤(c:Int)-s.b-1 by omega)
      grind
    · have h := Int.mul_nonneg (show 0≤-e by omega) (show 0≤(c:Int)-s.b-1 by omega)
      grind
    · have hq : e*((c:Int)-(expectedRoot s:Int))=0 := by grind
      have z := Int.mul_eq_zero.mp hq
      rcases z with w | w
      · contradiction
      · have heq : c=expectedRoot s := by omega
        simpa [heq] using h.2
  next _ =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
    have hm := hf.2 (c%f.m) (List.mem_range.mpr (Nat.mod_lt _ hf.1))
    have eq := eval_mod f.p c f.m
    simp only [Int.ofNat_eq_coe] at eq hm
    rw [hz] at eq
    exact False.elim ((bne_iff_ne.mp hm) (by simpa using eq.symm))

theorem prod_zero {d : Int} (hd : d≠0) (fs : List Factor) (c : Int) (h : ev (prod d fs) c=0) :
    ∃ f ∈ fs, ev f.p c=0 := by
  induction fs with
  | nil => simp [prod,ev] at h; contradiction
  | cons f fs ih =>
    rw [prod,ev_mul] at h
    obtain h | h := Int.mul_eq_zero.mp h
    · exact ⟨f,by simp,h⟩
    · obtain ⟨q,hq,hz⟩ := ih h
      exact ⟨q,by simp [hq],hz⟩

theorem row_sound (s : Row) (c : Nat) (hc : s.b<c) (hf : checkRow s=true)
    (hz : evalE (c:Int) (expr s.a s.b s.x s.o)=0) : exception s.a s.b s.x s.o c := by
  simp only [checkRow,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true] at hf
  rw [← ev_expr, hf.1.2] at hz
  obtain ⟨f,hm,hz⟩ := prod_zero hf.1.1 s.factors (c:Int) hz
  exact fac_sound s f c hc (hf.2 _ hm) hz

end MO511399.Census
