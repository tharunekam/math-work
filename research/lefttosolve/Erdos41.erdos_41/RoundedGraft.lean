module
public import PrefixTransplant
public import Init.Grind
@[expose] public section
namespace Erdos41.RoundedGraft
open PrefixTransplant

def UniqueAt (h : Nat) (P : Nat → Prop) : Prop :=
  ∀ u v : List Nat, Supported P u → Supported P v →
    u.length=h → v.length=h → u.sum=v.sum → u.Perm v

private theorem smaller {h : Nat} {P : Nat → Prop} (hp : UniqueAt h P)
    (s : Nat) (hs : P s) {u v : List Nat} (hu : Supported P u) (hv : Supported P v)
    (len : u.length=v.length) (bound : u.length≤h) (eqn : u.sum=v.sum) : u.Perm v := by
  let add := List.replicate (h-u.length) s
  have ha : Supported P add := by
    intro x hx
    have he := List.eq_of_mem_replicate hx
    simpa [he] using hs
  have supp (w : List Nat) (hw : Supported P w) : Supported P (add++w) := by
    intro x hx
    rcases List.mem_append.mp hx with hl|hr
    · exact ha x hl
    · exact hw x hr
  apply (List.perm_append_left_iff add).mp
  apply hp _ _ (supp u hu) (supp v hv)
  · simp only [add,List.length_append,List.length_replicate]
    omega
  · simp only [add,List.length_append,List.length_replicate]
    omega
  · simp [eqn]

def Tag (h C : Nat) (P : Nat → Prop) (k s a : Nat) : Prop :=
  ∃ w : List Nat, Supported P w ∧ w.length+k=h ∧ s=w.sum+C*k ∧ (k=0 → a=0)

/-- The two cross-multiplied inequalities express proximity of an integer slope
to a difference of physical old tags. The zero-count tag has no donor sum. -/
def Separates (h C p q R : Nat) (P : Nat → Prop) : Prop :=
  ∀ k l s t a b, Tag h C P k s a → Tag h C P l t b →
    q*s+p*a ≤ q*t+p*b+h*R → q*t+p*b ≤ q*s+p*a+h*R → a=b ∧ k=l

private theorem errors (f : Nat → Nat) (p q R : Nat)
    (valid : ∀x,q*f x≤p*x ∧ p*x≤q*f x+R) (w : List Nat) :
    q*(w.map f).sum≤p*w.sum ∧ p*w.sum≤q*(w.map f).sum+w.length*R := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hx := valid x
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
    omega

private theorem shifted (f : Nat → Nat) (C : Nat) (w : List Nat) :
    (w.map (fun x=>C+f x)).sum=C*w.length+(w.map f).sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]
    omega

private theorem near (x y e f a b H q : Nat) (eqn : x+e=y+f)
    (he : q*e≤a ∧ a≤q*e+H) (hf : q*f≤b ∧ b≤q*f+H) :
    q*x+a≤q*y+b+H ∧ q*y+b≤q*x+a+H := by
  have heq := congrArg (fun t : Nat=>q*t) eqn
  change q*(x+e)=q*(y+f) at heq
  simp only [Nat.mul_add] at heq
  omega

private theorem separate_words {h C p q R : Nat} {P T : Nat → Prop}
    (hP : UniqueAt h P) (hT : UniqueAt h T) (s t : Nat) (hs : P s) (ht : T t)
    (f : Nat → Nat) (valid : ∀x,q*f x≤p*x ∧ p*x≤q*f x+R)
    (sep : Separates h C p q R P) (u v y z : List Nat)
    (hu : Supported P u) (hv : Supported P v) (hy : Supported T y) (hz : Supported T z)
    (lu : u.length+y.length=h) (lv : v.length+z.length=h)
    (eqn : (u++y.map (fun x=>C+f x)).sum=(v++z.map (fun x=>C+f x)).sum) :
    u.Perm v ∧ y.Perm z := by
  let a:=u.sum+C*y.length
  let b:=v.sum+C*z.length
  have ta : Tag h C P y.length a y.sum := by
    refine ⟨u,hu,lu,rfl,?_⟩
    intro h0
    cases y <;> simp_all
  have tb : Tag h C P z.length b z.sum := by
    refine ⟨v,hv,lv,rfl,?_⟩
    intro h0
    cases z <;> simp_all
  have heq : a+(y.map f).sum=b+(z.map f).sum := by
    simp only [List.sum_append,shifted] at eqn
    simpa only [a,b,Nat.add_assoc] using eqn
  have ey := errors f p q R valid y
  have ez := errors f p q R valid z
  have byy := Nat.mul_le_mul_right R (show y.length≤h by omega)
  have bzz := Nat.mul_le_mul_right R (show z.length≤h by omega)
  obtain ⟨h₁,h₂⟩ := near a b _ _ (p*y.sum) (p*z.sum) (h*R) q heq
      ⟨ey.1,by omega⟩ ⟨ez.1,by omega⟩
  obtain ⟨sums,lens⟩ := sep _ _ _ _ _ _ ta tb h₁ h₂
  have tail := smaller hT t ht hy hz lens (by omega) sums
  have maps := (tail.map (fun x=>C+f x)).sum_nat
  simp only [List.sum_append] at eqn
  exact ⟨smaller hP s hs hu hv (by omega) (by omega) (by omega),tail⟩

def Join (P T : Nat → Prop) (g : Nat → Nat) (n : Nat) : Prop :=
  P n ∨ ∃x,T x ∧ n=g x

private theorem split_word (P T : Nat → Prop) (g : Nat → Nat) (w : List Nat)
    (hw : Supported (Join P T g) w) : ∃u y, Supported P u ∧ Supported T y ∧
      w.Perm (u++y.map g) := by
  induction w with
  | nil => exact ⟨[],[],by simp [Supported],by simp [Supported],.nil⟩
  | cons x w ih =>
    obtain ⟨u,y,hu,hy,hp⟩ := ih (fun z hz=>hw z (List.mem_cons_of_mem _ hz))
    rcases hw x (by simp) with hx|⟨a,ha,rfl⟩
    · refine ⟨x::u,y,?_,hy,hp.cons x⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hl
      · exact hx
      · exact hu z hl
    · refine ⟨u,a::y,hu,?_,List.perm_cons_append_cons _ hp⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hl
      · exact ha
      · exact hy z hl

theorem graft {h C p q R : Nat} {P T : Nat → Prop}
    (hP : UniqueAt h P) (hT : UniqueAt h T) (s t : Nat) (hs : P s) (ht : T t)
    (f : Nat → Nat) (valid : ∀x,q*f x≤p*x ∧ p*x≤q*f x+R)
    (sep : Separates h C p q R P) :
    UniqueAt h (Join P T (fun x=>C+f x)) := by
  intro l m hl hm ll lm he
  obtain ⟨u,y,hu,hy,hly⟩ := split_word _ _ _ l hl
  obtain ⟨v,z,hv,hz,hmz⟩ := split_word _ _ _ m hm
  have lu := hly.length_eq
  have lv := hmz.length_eq
  simp only [List.length_append,List.length_map] at lu lv
  obtain ⟨old,donor⟩ := separate_words hP hT s t hs ht f valid sep u v y z hu hv hy hz
    (by omega) (by omega) (hly.sum_nat.symm.trans (he.trans hmz.sum_nat))
  exact hly.trans ((old.append (donor.map _)).trans hmz.symm)

end Erdos41.RoundedGraft
#print axioms Erdos41.RoundedGraft.graft
