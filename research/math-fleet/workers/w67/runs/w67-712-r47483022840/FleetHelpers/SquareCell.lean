prelude
import FleetHelpers.SquarePolar

namespace FleetHelpers.SquarePolar

def checkRays (k : Int) (l : Bool) (r : List Vec) : Bool :=
  r.all (fun u => r.all (fun v => r.all (fun w => decide (0 ≤ polar k l u v w))))

private theorem every {α : Type} (f : α → Bool) (s : List α) (h : s.all f = true)
    (v : α) (hv : v ∈ s) : f v = true := by
  induction s with
  | nil => cases hv
  | cons a l ih =>
    have eq : (f a && l.all f) = true := h
    have both := Bool.and_eq_true_iff.mp eq
    cases hv with
    | head => exact both.1
    | tail _ hj => exact ih both.2 hj

theorem checks (k : Int) (l : Bool) (r : List Vec) (h : checkRays k l r = true)
    {p : Vec} (cp : Cone r p) : 0 ≤ raw k l p p p :=
  certified k l (fun u hu v hv w hw => of_decide_eq_true
    (every _ _ (every _ _ (every _ _ h u hu) v hv) w hw)) cp

def sumFive (a b c d e : Vec) : Vec := plus a (plus b (plus c (plus d e)))

theorem coneFive (a b c d e : Vec) (A B C D E : Int)
    (ha : 0≤A) (hb : 0≤B) (hc : 0≤C) (hd : 0≤D) (he : 0≤E) :
    Cone [a,b,c,d,e] (sumFive (scale A a) (scale B b) (scale C c) (scale D d) (scale E e)) :=
  Cone.add (Cone.mul A ha (Cone.ray (List.Mem.head _))) (Cone.add (Cone.mul B hb (Cone.ray (List.Mem.tail _ (List.Mem.head _))))
    (Cone.add (Cone.mul C hc (Cone.ray (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (Cone.add (Cone.mul D hd (Cone.ray (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (Cone.mul E he (Cone.ray (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))

theorem unscale (k : Int) (l : Bool) (v : Vec) (ok : 0 ≤ raw k l (scale 2 v) (scale 2 v) (scale 2 v)) :
    0 ≤ raw k l v v v := by
  have a := diagonal k l (scale 2 v)
  rw [scale_left _ _ (by decide : (0:Int)≤2)] at a
  rw [sym12 k l (scale 2 v) v (scale 2 v),scale_left _ _ (by decide : (0:Int)≤2)] at a
  rw [sym23 k l v (scale 2 v) v,sym12 k l (scale 2 v) v v,scale_left _ _ (by decide : (0:Int)≤2),diagonal] at a
  omega

def cubeScore (k : Int) (p : Vec) := raw k (decide (p.a+p.b+p.c+p.d ≤ p.t)) p p p

theorem withLow (k : Int) (p : Vec) (h : p.a+p.b+p.c+p.d ≤ p.t) (ok : 0 ≤ raw k true p p p) :
    0 ≤ cubeScore k p := by simpa only [cubeScore,decide_eq_true h] using ok

theorem withHigh (k : Int) (p : Vec) (h : p.t ≤ p.a+p.b+p.c+p.d) (ok : 0 ≤ raw k false p p p) :
    0 ≤ cubeScore k p := by
  unfold cubeScore
  by_cases eq : p.a+p.b+p.c+p.d ≤ p.t
  · have zero : p.t-p.a-p.b-p.c-p.d=0 := by omega
    simpa [decide_eq_true eq,raw,cell,zero] using ok
  · simpa only [decide_eq_false eq] using ok

#print axioms unscale
end FleetHelpers.SquarePolar
