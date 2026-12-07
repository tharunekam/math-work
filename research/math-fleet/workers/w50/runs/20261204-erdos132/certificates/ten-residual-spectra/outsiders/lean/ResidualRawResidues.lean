import ResidualScreenCore
import ScaledTrilateration
import ResidualWidthTransfer

namespace Erdos132.ResidualResidues

open Erdos132.ResidualScreen (Geometry Triple frame compute spoke plus times minus)
open Erdos132.TenResidualExtensions (Carrier)
open Erdos132.ScaledTrilateration (areaFactor normNumerator spokeNumerator)

@[simp] theorem cast_plus (p : ℕ) (a b : ℕ) : (plus p a b : ZMod p)=(a:ZMod p)+b := by
  simp [plus]

@[simp] theorem cast_times (p : ℕ) (a b : ℕ) : (times p a b : ZMod p)=(a:ZMod p)*b := by
  simp [times]

@[simp] theorem cast_minus (p : ℕ) [NeZero p] (a b : ℕ) :
    (minus p a b : ZMod p)=(a:ZMod p)-b := by
  have lim : b%p≤a%p+p := by
    have := Nat.mod_lt b (NeZero.pos p)
    omega
  simp [minus,Nat.cast_sub lim]

def deltas [CommRing K] (hue : ℕ → K) : Option Triple → K × K
  | none => (0,0)
  | some q => (hue q.1-hue q.2.1,hue q.1-hue q.2.2)

def first [CommRing K] (hue : ℕ → K) (v : ℕ → ℕ → K) (s : Triple) (k : Option Triple) : K :=
  normNumerator (v s.1 s.2.1) (v s.1 s.2.2) (v s.2.1 s.2.2)
    (deltas hue k).1 (deltas hue k).2

def area [CommRing K] (v : ℕ → ℕ → K) (s : Triple) : K :=
  areaFactor (v s.1 s.2.1) (v s.1 s.2.2) (v s.2.1 s.2.2)

def sample [CommRing K] (hue : ℕ → K) (v : ℕ → ℕ → K) (s : Triple) (k : Option Triple)
    (w : ℕ) : K :=
  spokeNumerator (v s.1 s.2.1) (v s.1 s.2.2) (v s.2.1 s.2.2)
    (deltas hue k).1 (deltas hue k).2 (v s.1 w) (v s.2.1 w) (v s.2.2 w)

def terms [CommRing K] (hue : ℕ → K) (v : ℕ → ℕ → K) (old : List ℕ) (s : Triple)
    (k : Option Triple) : List K :=
  old.map (fun z=>area v s*hue z) ++ (List.range 10).map (sample hue v s k)

theorem map_terms [CommRing K] [CommRing J] (f : K →+* J) (hue : ℕ → K)
    (v : ℕ → ℕ → K) (old : List ℕ) (s : Triple) (k : Option Triple) :
    (terms hue v old s k).map f=terms (fun i=>f (hue i)) (fun i j=>f (v i j)) old s k := by
  cases k <;> simp [terms,area,sample,deltas,List.map_map,Function.comp_def,
    Erdos132.ScaledTrilateration.map_area,Erdos132.ScaledTrilateration.map_spoke]

abbrev finiteHue (g : Geometry) (i : ℕ) : ZMod g.p := g.val i
abbrev finiteMatrix (g : Geometry) (c : Carrier) (i j : ℕ) : ZMod g.p := g.d c i j

theorem raw_area (g : Geometry) [NeZero g.p] (c : Carrier) (s : Triple) :
    ((frame g c s).area : ZMod g.p)=area (finiteMatrix g c) s := by
  simp [frame,area,areaFactor,finiteMatrix]
  <;> ring

theorem raw_first (g : Geometry) [NeZero g.p] (c : Carrier) (s : Triple) (k : Option Triple) :
    ((compute g (frame g c s) k).e:ZMod g.p)=first (finiteHue g) (finiteMatrix g c) s k := by
  cases k <;> simp [compute,frame,first,normNumerator,deltas,finiteHue,finiteMatrix]
    <;> ring

theorem raw_spoke (g : Geometry) [NeZero g.p] (c : Carrier) (s : Triple)
    (k : Option Triple) (w : ℕ) :
    (spoke g c (frame g c s) (compute g (frame g c s) k) w : ZMod g.p) =
      sample (finiteHue g) (finiteMatrix g c) s k w := by
  cases k <;> simp [spoke,compute,frame,sample,spokeNumerator,normNumerator,
    areaFactor,deltas,finiteHue,finiteMatrix]
    <;> ring

theorem raw_width_list (g : Geometry) [NeZero g.p] (c : Carrier) (s : Triple)
    (k : Option Triple) :
    (terms (finiteHue g) (finiteMatrix g c) g.old s k).map ZMod.val =
      g.old.map (fun i=>times g.p (frame g c s).area (g.val i)) ++
        (List.range 10).map (spoke g c (frame g c s) (compute g (frame g c s) k)) := by
  unfold terms
  rw [List.map_append,List.map_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i _
    change ZMod.val (area (finiteMatrix g c) s*finiteHue g i) = _
    rw [←raw_area, ←cast_times]
    simp [times,Nat.mod_mod]
  · apply List.map_congr_left
    intro i _
    change ZMod.val (sample (finiteHue g) (finiteMatrix g c) s k i) = _
    rw [←raw_spoke,ZMod.val_natCast]
    simp [spoke,minus,Nat.mod_mod]

#print axioms map_terms
#print axioms raw_area
#print axioms raw_first
#print axioms raw_spoke
#print axioms raw_width_list

end Erdos132.ResidualResidues
