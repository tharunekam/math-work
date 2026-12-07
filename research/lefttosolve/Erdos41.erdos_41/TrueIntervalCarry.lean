module
prelude
public import Init
public import Lean.Elab.Tactic.Omega
@[expose] public section

namespace Erdos41.TrueIntervalCarry

def Supported (P : Nat → Prop) (xs : List Nat) : Prop :=
  ∀ a∈xs, P a

def Law (P : Nat → Prop) (k : Nat) (f : Nat → Int) : Prop :=
  ∀ xs ys : List Nat, Supported P xs → Supported P ys →
    xs.length=k → ys.length=k → xs.sum=ys.sum → (xs.map f).sum=(ys.map f).sum

structure Buffer (P : Nat → Prop) (T σ t : Nat) where
  word : Nat → List Nat
  supported : ∀ r<T, Supported P (word r)
  length : ∀ r<T, (word r).length=t
  total : ∀ r<T, (word r).sum=σ+r

private theorem sup_cons {P : Nat → Prop} {a : Nat} {xs : List Nat}
    (ha : P a) (hs : Supported P xs) : Supported P (a::xs) := by
  intro z hz
  rcases List.mem_cons.mp hz with h|h
  · exact h ▸ ha
  · exact hs z h

private theorem single {P : Nat → Prop} {T σ t : Nat} (b : Buffer P T σ t)
    (f : Nat → Int) (law : Law P (t+1) f) (r s a e : Nat)
    (hr : r<T) (hs : s<T) (ha : P a) (he : P e) (h : r+a=s+e) :
    (b.word r |>.map f).sum+f a=(b.word s |>.map f).sum+f e := by
  have hh := law (a::b.word r) (e::b.word s)
    (sup_cons ha (b.supported r hr)) (sup_cons he (b.supported s hs))
    (by simp [b.length r hr]) (by simp [b.length s hs])
    (by simp only [List.sum_cons,b.total r hr,b.total s hs]; omega)
  simp only [List.map_cons,List.sum_cons] at hh
  omega

private theorem carry {P : Nat → Prop} {T σ t : Nat} (b : Buffer P T σ t)
    (f : Nat → Int) (law : Law P (t+1) f) (hz : f 0=0) (p0 : P 0) (pT : P T)
    (r a : Nat) (hr : r<T) (ha : P a) (hT : a≤T) :
    ∃ s c : Nat, s<T ∧ r+a=s+T*c ∧
      (b.word r |>.map f).sum+f a=(b.word s |>.map f).sum+(c:Int)*f T := by
  rcases Nat.lt_or_ge (r+a) T with hl|hl
  · refine ⟨r+a,0,hl,by simp,?_⟩
    simpa [hz] using single b f law r (r+a) a 0 hr hl ha p0 (by omega)
  · have hs : r+a-T<T := by omega
    refine ⟨r+a-T,1,hs,by simp; omega,?_⟩
    simpa using single b f law r (r+a-T) a T hr hs ha pT (by omega)

private theorem normal {P : Nat → Prop} {T σ t : Nat} (b : Buffer P T σ t)
    (f : Nat → Int) (law : Law P (t+1) f) (hz : f 0=0) (p0 : P 0) (pT : P T)
    (bounded : ∀ a, P a → a≤T) (xs : List Nat) (hs : Supported P xs)
    (r : Nat) (hr : r<T) :
    ∃ s c : Nat, s<T ∧ r+xs.sum=s+T*c ∧
      (b.word r |>.map f).sum+(xs.map f).sum=(b.word s |>.map f).sum+(c:Int)*f T := by
  induction xs generalizing r with
  | nil => exact ⟨r,0,hr,by simp,by simp⟩
  | cons a xs ih =>
    have ha := hs a (.head _)
    have hx : Supported P xs := fun v hv => hs v (.tail _ hv)
    obtain ⟨s,c,hst,hsc,hmark⟩ := carry b f law hz p0 pT r a hr ha (bounded a ha)
    obtain ⟨s',d,hst',hsd,htail⟩ := ih hx s hst
    refine ⟨s',c+d,hst',?_,?_⟩
    · simp only [List.sum_cons,Nat.mul_add]
      omega
    · simp only [List.map_cons,List.sum_cons,Int.natCast_add,Int.add_mul]
      omega

private theorem unique_parts (T r s c d : Nat) (hr : r<T) (hs : s<T)
    (h : r+T*c=s+T*d) : r=s ∧ c=d := by
  rcases Nat.lt_trichotomy c d with hl|he|hg
  · have hh := Nat.mul_le_mul_left T (show c+1≤d by omega)
    rw [Nat.mul_succ] at hh
    omega
  · subst d
    omega
  · have hh := Nat.mul_le_mul_left T (show d+1≤c by omega)
    rw [Nat.mul_succ] at hh
    omega

/-- A map normalized at zero and respecting the single bounded relation order
respects every physical equality, including words of different lengths. -/
theorem all_orders {P : Nat → Prop} {T σ t : Nat} (b : Buffer P T σ t)
    (f : Nat → Int) (law : Law P (t+1) f) (hz : f 0=0) (p0 : P 0) (pT : P T)
    (hp : 0<T) (bounded : ∀ a, P a → a≤T) (xs ys : List Nat)
    (hx : Supported P xs) (hy : Supported P ys) (eq : xs.sum=ys.sum) :
    (xs.map f).sum=(ys.map f).sum := by
  obtain ⟨r,c,hr,hc,hf⟩ := normal b f law hz p0 pT bounded xs hx 0 hp
  obtain ⟨s,d,hs,hd,hg⟩ := normal b f law hz p0 pT bounded ys hy 0 hp
  obtain ⟨h1,h2⟩ := unique_parts T r s c d hr hs (by omega)
  subst s
  subst d
  omega

end Erdos41.TrueIntervalCarry
#print axioms Erdos41.TrueIntervalCarry.all_orders
