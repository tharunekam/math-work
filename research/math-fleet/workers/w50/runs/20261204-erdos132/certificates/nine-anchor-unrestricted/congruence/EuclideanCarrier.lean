import Init

namespace Erdos132.EuclideanCarrier

abbrev Point := Int × Int

structure Motion where
  reflected : Bool
  real : Int
  omega : Int
  shiftX : Int
  shiftY : Int
  deriving DecidableEq, BEq, Repr

def denominator : Int := 13104

def conjugate (p : Point) : Point := (p.1+p.2,-p.2)

def multiply (p q : Point) : Point :=
  (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1+p.2*q.2)

def minus (p q : Point) : Point := (p.1-q.1,p.2-q.2)
def plus (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def scaled (q : Int) (p : Point) : Point := (q*p.1,q*p.2)
def normSq (p : Point) : Int := p.1*p.1+p.1*p.2+p.2*p.2

def Motion.act (m : Motion) (p : Point) : Point :=
  plus (multiply (m.real,m.omega) (if m.reflected then conjugate p else p)) (m.shiftX,m.shiftY)

/-- The coefficients of the unique direct or reflected similarity carrying the
two specified source sites to the ordered target sites, after clearing the common
positive denominator. The divisibility obligation is checked on the source pair. -/
def alignment (mirror : Bool) (p q x y : Point) : Motion :=
  let a := if mirror then conjugate p else p
  let b := if mirror then conjugate q else q
  let delta := minus b a
  let coefficient := scaled (denominator/normSq delta) (multiply (minus y x) (conjugate delta))
  let shift := minus (scaled denominator x) (multiply coefficient a)
  ⟨mirror,coefficient.1,coefficient.2,shift.1,shift.2⟩

def overlap (oldScaled source : List Point) (m : Motion) : Nat :=
  source.countP (fun p => oldScaled.contains (m.act p))

def fits (oldScaled source : List Point) (threshold : Nat) (allowed : List Motion) (m : Motion) : Bool :=
  decide (overlap oldScaled source m<threshold) || decide (m∈allowed)

def row (old source : List Point) (threshold : Nat) (allowed : List Motion) (i j : Nat) : Bool :=
  let a := source.getD i (0,0)
  let b := source.getD j (0,0)
  let d := normSq (minus b a)
  let marked := old.map (scaled denominator)
  decide (0<d ∧ (denominator/d)*d=denominator) &&
  old.all fun x => old.all fun y => x==y ||
    (fits marked source threshold allowed (alignment false a b x y) &&
     fits marked source threshold allowed (alignment true a b x y))

def complete (old source : List Point) (threshold : Nat) (allowed : List Motion) : Bool :=
  (List.range source.length).all fun j => (List.range j).all fun i => row old source threshold allowed i j

/-- Keep the last occurrence of each integer point. -/
def unique : List Point → List Point
  | [] => []
  | a::l => if a∈l then unique l else a :: unique l

theorem unique_members (l : List Point) (p : Point) : p∈unique l ↔ p∈l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a∈l
    · rw [unique,if_pos ha,ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ ha) id⟩
    · simp only [unique,if_neg ha,List.mem_cons,ih]

theorem unique_nodup (l : List Point) : (unique l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    by_cases ha : a∈l
    · simpa only [unique,if_pos ha] using ih
    · rw [unique,if_neg ha,List.nodup_cons]
      exact ⟨fun h => ha ((unique_members l a).1 h),ih⟩

def jointSize (old p q : List Point) (m n : Motion) : Nat :=
  (unique (old.map (scaled denominator) ++ p.map m.act ++ q.map n.act)).length

def tooLarge (old p q : List Point) (bound : Nat) (allowed : List Motion) (m : Motion) : Bool :=
  allowed.all fun n => decide (bound<jointSize old p q m n)

theorem covers_pair {old source : List Point} {threshold : Nat} {allowed : List Motion}
    (ok : complete old source threshold allowed=true) {i j : Nat} (ij : i<j) (bounded : j<source.length) :
    row old source threshold allowed i j=true :=
  List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_range.mpr bounded)) i (List.mem_range.mpr ij)

theorem from_pair {old source : List Point} {threshold : Nat} {allowed : List Motion} {i j : Nat}
    (r : row old source threshold allowed i j=true) {x y : Point} (hx : x∈old) (hy : y∈old)
    (sep : x≠y) (mirror : Bool) (reaches : threshold≤overlap (old.map (scaled denominator)) source
      (alignment mirror (source.getD i (0,0)) (source.getD j (0,0)) x y)) :
    alignment mirror (source.getD i (0,0)) (source.getD j (0,0)) x y∈allowed := by
  have all := (Bool.and_eq_true_iff.mp r).2
  have h := List.all_eq_true.mp (List.all_eq_true.mp all x hx) y hy
  have falseEq : (x==y)=false := by simpa using sep
  rw [falseEq,Bool.false_or] at h
  have pass : fits (old.map (scaled denominator)) source threshold allowed
      (alignment mirror (source.getD i (0,0)) (source.getD j (0,0)) x y)=true := by
    cases mirror with
    | false => exact (Bool.and_eq_true_iff.mp h).1
    | true => exact (Bool.and_eq_true_iff.mp h).2
  have ltFalse : ¬overlap (old.map (scaled denominator)) source
      (alignment mirror (source.getD i (0,0)) (source.getD j (0,0)) x y)<threshold :=
    Nat.not_lt_of_ge reaches
  simpa [fits,ltFalse] using pass

theorem union_lower {old p q : List Point} {bound : Nat} {left right : List Motion}
    (all : left.all (tooLarge old p q bound right)=true) {m n : Motion} (hm : m∈left) (hn : n∈right) :
    bound<jointSize old p q m n :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all m hm) n hn)

end Erdos132.EuclideanCarrier
#print axioms Erdos132.EuclideanCarrier.covers_pair
#print axioms Erdos132.EuclideanCarrier.from_pair
#print axioms Erdos132.EuclideanCarrier.union_lower
