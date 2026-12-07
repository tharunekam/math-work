import FieldSpokePlaneRows

namespace Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane)

theorem scaled_palette {r : Model} {s t : ℝ} {x : Nat → Plane}
    (root : equation r.m t=0) (data : Realizes r s t x)
    (closed : ∀ z∈r.palette, Closed r.m z)
    {a b c : Nat} (ha : a<r.n) (hb : b<r.n) (hc : c<r.n) :
    let f := frame r a b c
    (∀ z∈f.radii, Closed r.m z) ∧
      f.radii.map (fun v => eval v t) =
      r.palette.map (fun v => gram s (x a) (x b) (x c)*eval v t) := by
  have hG := (represents_frame root data ha hb hc).2.2.2
  constructor
  · intro z hz
    change z∈r.palette.map (mul r.m (frame r a b c).G) at hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact mul_closed _ _ _ (closed v hv)
  · change (r.palette.map (mul r.m (frame r a b c).G)).map _=_
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    change eval (mul r.m (frame r a b c).G v) t=_
    rw [eval_mul root _ _ (closed v hv),hG.2]

/-- A common nonzero Gram determinant does not change which measured distance
is new, even when the actual radii are irrational and the scale is arbitrary. -/
theorem identify_scaled {r : Model} {t G D : ℝ} {old ds : List ℝ} {radii ys : List V}
    (root : equation r.m t=0) (irr : Irreducible (modulusPoly r.m))
    (nz : G≠0) (coeff : ∀ v∈radii++ys, Closed r.m v)
    (palette : radii.map (fun v => eval v t)=old.map (fun x => G*x))
    (rows : ys.map (fun v => eval v t)=ds.map (fun x => G*x))
    (disjoint : ∀ d∈ds, d≠0) (fresh : D∉old) (hit : D∈ds)
    (all : ∀ d∈ds, d∈old ∨ d=D) :
    ∃ z∈ys, eval z t=G*D ∧ identify radii ys=.star (encode (labels radii ys)) z := by
  have locate {v : V} (hv : v∈ys) : ∃ d∈ds, G*d=eval v t := by
    apply List.mem_map.mp
    rw [←rows]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  apply star_of_reduced_values root irr coeff
  · intro v hv
    obtain ⟨d,hd,e⟩ := locate hv
    rw [←e]
    exact mul_ne_zero nz (disjoint d hd)
  · rw [palette]
    intro h
    obtain ⟨d,hd,e⟩ := List.mem_map.mp h
    exact fresh ((mul_left_cancel₀ nz e) ▸ hd)
  · have : G*D∈ys.map (fun v => eval v t) := by
      rw [rows]
      exact List.mem_map.mpr ⟨D,hit,rfl⟩
    exact List.mem_map.mp this
  · intro v hv
    obtain ⟨d,hd,e⟩ := locate hv
    rcases all d hd with oldmem|eq
    · left
      rw [palette]
      exact List.mem_map.mpr ⟨d,oldmem,e⟩
    · right
      simpa only [eq] using e.symm

theorem identify_actual {r : Model} {s t D : ℝ} {x : Nat → Plane}
    (p : Plane) (root : equation r.m t=0) (irr : Irreducible (modulusPoly r.m))
    (data : Realizes r s t x) (pc : ∀ z∈r.palette, Closed r.m z)
    {a b c : Nat} (ha : a<r.n) (hb : b<r.n) (hc : c<r.n) (sn : s≠0)
    (noncol : determinant (x a) (x b) (x c)≠0)
    {u v : V} (hu : Represents r.m t u (projection s (x a) (x b) p))
    (hv : Represents r.m t v (projection s (x a) (x c) p))
    (disjoint : ∀ i<r.n, length s p (x i)≠0)
    (fresh : D∉r.palette.map (fun v => eval v t))
    (hit : ∃ i<r.n, length s p (x i)=D)
    (allowed : ∀ i<r.n, length s p (x i)∈r.palette.map (fun v => eval v t) ∨ length s p (x i)=D) :
    let f := frame r a b c
    let ys := numerators r f u v (radiusNumerator r f u v)
    ∃ z∈ys, eval z t=gram s (x a) (x b) (x c)*D ∧
      identify f.radii ys=.star (encode (labels f.radii ys)) z := by
  let old := r.palette.map (fun v => eval v t)
  let ds := (List.range r.n).map (fun i => length s p (x i))
  obtain ⟨oc,ov⟩ := scaled_palette root data pc ha hb hc
  obtain ⟨nc,nv⟩ := all_actual_rows p root data ha hb hc hu hv
  apply identify_scaled (old:=old) (ds:=ds) root irr (gram_ne_zero sn noncol)
  · intro v hv
    exact (List.mem_append.mp hv).elim (oc v) (nc v)
  · simpa only [old,List.map_map,Function.comp_def] using ov
  · simpa only [ds,List.map_map,Function.comp_def] using nv
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact disjoint i (List.mem_range.mp hi)
  · exact fresh
  · obtain ⟨i,hi,eq⟩ := hit
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,eq⟩
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact allowed i (List.mem_range.mp hi)

end Erdos132.FieldSpoke.PlaneFrame

#print axioms Erdos132.FieldSpoke.PlaneFrame.scaled_palette
#print axioms Erdos132.FieldSpoke.PlaneFrame.identify_scaled
#print axioms Erdos132.FieldSpoke.PlaneFrame.identify_actual
