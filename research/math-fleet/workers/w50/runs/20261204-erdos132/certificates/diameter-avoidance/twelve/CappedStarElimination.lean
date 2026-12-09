import SmallFieldPullback

namespace Erdos132.CappedStar
open Erdos132.FourCoefficient
open scoped BigOperators
set_option maxRecDepth 100000

/-- Integer polynomial representatives of degree strictly below the chosen modulus. -/
abbrev K (m : Modulus) := {v : V // Closed m v}

def integer (m : Modulus) (c : ℤ) : K m := ⟨constant c,constant_closed m c⟩
def plus {m} (a b : K m) : K m := ⟨add a.val b.val,add_closed a.property b.property⟩
def minus {m} (a b : K m) : K m := ⟨sub a.val b.val,sub_closed a.property b.property⟩
def times {m} (a b : K m) : K m := ⟨mul m a.val b.val,mul_closed m a.val b.val b.property⟩
def scaled {m} (c : ℤ) (a : K m) : K m := ⟨scale c a.val,scale_closed a.property c⟩
def ev {m} (t : ℝ) (a : K m) : ℝ := eval a.val t

@[simp] theorem ev_integer (m : Modulus) (t : ℝ) (c : ℤ) : ev t (integer m c)=(c:ℝ) := by
  simp [ev,integer,eval,constant]
@[simp] theorem ev_plus {m} (t : ℝ) (a b : K m) : ev t (plus a b)=ev t a+ev t b := eval_add _ _ _
@[simp] theorem ev_minus {m} (t : ℝ) (a b : K m) : ev t (minus a b)=ev t a-ev t b := eval_sub _ _ _
@[simp] theorem ev_scaled {m} (t : ℝ) (c : ℤ) (a : K m) :
    ev t (scaled c a)=(c:ℝ)*ev t a := eval_scale _ _ _
theorem ev_times {m t} (hr : equation m t=0) (a b : K m) :
    ev t (times a b)=ev t a*ev t b := eval_mul hr _ _ b.property

theorem ev_ne_zero {m t} (hr : equation m t=0) (irr : Irreducible (modulusPoly m))
    {a : K m} (nz : a≠integer m 0) : ev t a≠0 := by
  intro same
  apply nz
  apply Subtype.ext
  have value : ev t a=ev t (integer m 0) := by simpa using same
  exact eval_injective hr irr a.property (integer m 0).property value

abbrev Lin (m : Modulus) := Fin 3→K m
abbrev Quad (m : Modulus) := Fin 6→K m

def lc {m} (a : K m) : Lin m := ![a,integer m 0,integer m 0]
def lx (m : Modulus) : Lin m := ![integer m 0,integer m 1,integer m 0]
def ly (m : Modulus) : Lin m := ![integer m 0,integer m 0,integer m 1]
def lval {m} (t x y : ℝ) (a : Lin m) := ev t (a 0)+ev t (a 1)*x+ev t (a 2)*y
def qval {m} (t x y : ℝ) (a : Quad m) := ev t (a 0)+ev t (a 1)*x+ev t (a 2)*y+
  ev t (a 3)*x^2+ev t (a 4)*(x*y)+ev t (a 5)*y^2

def prod {m} (a b : Lin m) : Quad m :=
  ![times (a 0) (b 0),plus (times (a 1) (b 0)) (times (a 0) (b 1)),
    plus (times (a 0) (b 2)) (times (a 2) (b 0)),times (a 1) (b 1),
    plus (times (a 1) (b 2)) (times (a 2) (b 1)),times (a 2) (b 2)]

theorem prod_value {m t} (hr : equation m t=0) (x y : ℝ) (a b : Lin m) :
    qval t x y (prod a b)=lval t x y a*lval t x y b := by
  simp [qval,prod,lval,ev_times hr]
  ring

def scalar {m n} (v : K m) (a : Fin n→K m) := fun i=>times v (a i)
def subtract {m n} (a b : Fin n→K m) := fun i=>minus (a i) (b i)
def linearAdd {m n} (a b : Fin n→K m) := fun i=>plus (a i) (b i)

theorem qscale {m t} (hr : equation m t=0) (x y : ℝ) (c : K m) (a : Quad m) :
    qval t x y (scalar c a)=ev t c*qval t x y a := by
  simp [qval,scalar,ev_times hr]
  ring
theorem qsub {m} (t x y : ℝ) (a b : Quad m) :
    qval t x y (subtract a b)=qval t x y a-qval t x y b := by
  simp [qval,subtract]
  ring
theorem qadd {m} (t x y : ℝ) (a b : Quad m) :
    qval t x y (linearAdd a b)=qval t x y a+qval t x y b := by
  simp [qval,linearAdd]
  ring

def divide {m} (a : K m) (g : ℤ) : K m :=
  ⟨⟨a.val.a/g,a.val.b/g,a.val.c/g,a.val.d/g⟩,by
    obtain ⟨v,h⟩ := a
    cases m with
    | linear =>
      obtain ⟨hb,hc,hd⟩ := h
      exact ⟨by simp [hb],by simp [hc],by simp [hd]⟩
    | quadratic =>
      obtain ⟨hc,hd⟩ := h
      exact ⟨by simp [hc],by simp [hd]⟩
    | cubic =>
      change v.d / g = 0
      change v.d = 0 at h
      simp [h]
    | quartic => trivial⟩

def content {m} (a : Quad m) : ℕ :=
  (List.finRange 6).foldl (fun n i=>Nat.gcd n (Nat.gcd (a i).val.a.natAbs
    (Nat.gcd (a i).val.b.natAbs (Nat.gcd (a i).val.c.natAbs (a i).val.d.natAbs)))) 0

def primitive {m} (a : Quad m) : Quad m :=
  let g:=content a
  let b:=fun i=>divide (a i) (g:ℤ)
  if 1<g ∧ ∀ i,scaled (g:ℤ) (b i)=a i then b else a

theorem primitive_zero {m} (t x y : ℝ) (a : Quad m) :
    qval t x y (primitive a)=0 ↔ qval t x y a=0 := by
  dsimp only [primitive]
  split
  · rename_i h
    have gpos : (0:ℝ)<(content a:ℝ) := by exact_mod_cast (show 0<content a by omega)
    have eq : qval t x y a=(content a:ℝ)*qval t x y (fun i=>divide (a i) (content a:ℤ)) := by
      unfold qval
      conv_lhs => rw [←h.2 0,←h.2 1,←h.2 2,←h.2 3,←h.2 4,←h.2 5]
      simp only [ev_scaled,Int.cast_natCast]
      ring
    rw [eq,mul_eq_zero]
    simp [gpos.ne']
  · rfl

abbrev Pivot (m : Modulus) := Fin 6 × Quad m

def eliminate {m} (p : Pivot m) (v : Quad m) : Quad m :=
  if p.2 p.1=integer m 0 ∨ v p.1=integer m 0 then v
  else primitive (subtract (scalar (p.2 p.1) v) (scalar (v p.1) p.2))

theorem eliminate_zero {m t} (hr : equation m t=0) (irr : Irreducible (modulusPoly m))
    (x y : ℝ) (p : Pivot m) (v : Quad m) (eq : qval t x y p.2=0) :
    qval t x y (eliminate p v)=0 ↔ qval t x y v=0 := by
  unfold eliminate
  split
  · rfl
  · rename_i h
    have nz := ev_ne_zero hr irr (fun z=>h (Or.inl z))
    rw [primitive_zero,qsub,qscale hr,qscale hr,eq,mul_zero,sub_zero,mul_eq_zero]
    simp [nz]

def reduce {m} (basis : List (Pivot m)) (v : Quad m) : Quad m :=
  basis.foldl (fun current p=>eliminate p current) v

def extend {m} (basis : List (Pivot m)) (row : Quad m) : List (Pivot m) :=
  let v:=reduce basis row
  match (List.finRange 6).find? (fun i=>decide (v i≠integer m 0)) with
  | none=>basis
  | some i=>basis++[(i,v)]

theorem reduce_zero {m t} (hr : equation m t=0) (irr : Irreducible (modulusPoly m))
    (x y : ℝ) (basis : List (Pivot m)) (ok : ∀ p∈basis,qval t x y p.2=0) (v : Quad m) :
    qval t x y (reduce basis v)=0 ↔ qval t x y v=0 := by
  induction basis generalizing v with
  | nil => rfl
  | cons p tail ih =>
    change qval t x y (reduce tail (eliminate p v))=0 ↔ _
    exact (ih (fun w h=>ok w (List.mem_cons_of_mem _ h)) _).trans
      (eliminate_zero hr irr x y p v (ok p (List.mem_cons_self ..)))

theorem basis_zero {m t} (hr : equation m t=0) (irr : Irreducible (modulusPoly m))
    (x y : ℝ) (rows : List (Quad m)) (known : ∀v∈rows,qval t x y v=0)
    (initial : List (Pivot m)) (start : ∀p∈initial,qval t x y p.2=0) :
    ∀p∈rows.foldl extend initial,qval t x y p.2=0 := by
  induction rows generalizing initial with
  | nil => exact start
  | cons r rest ih =>
    apply ih (fun v h=>known v (List.mem_cons_of_mem _ h))
    intro p hp
    dsimp only [extend] at hp
    split at hp
    · exact start p hp
    · rcases List.mem_append.mp hp with prev|last
      · exact start p prev
      · simp only [List.mem_singleton] at last
        subst p
        exact (reduce_zero hr irr x y initial start r).mpr (known r (List.mem_cons_self ..))

def refutes {m} (rows targets : List (Quad m)) : Bool :=
  let basis:=rows.foldl extend []
  targets.any fun q=>decide (∀i,reduce basis q i=integer m 0)

theorem refutes_sound {m t} (hr : equation m t=0) (irr : Irreducible (modulusPoly m))
    (x y : ℝ) {rows targets : List (Quad m)} (proof : refutes rows targets=true)
    (known : ∀v∈rows,qval t x y v=0) (nonzero : ∀v∈targets,qval t x y v≠0) : False := by
  obtain ⟨q,hq,done⟩ := List.any_eq_true.mp proof
  let basis:=rows.foldl extend []
  have zero : ∀i,reduce basis q i=integer m 0 := of_decide_eq_true done
  have all := basis_zero hr irr x y rows known [] (by simp)
  have empty : qval t x y (reduce basis q)=0 := by simp [qval,zero]
  exact nonzero q hq ((reduce_zero hr irr x y basis all q).mp empty)

end Erdos132.CappedStar
#print axioms Erdos132.CappedStar.refutes_sound
