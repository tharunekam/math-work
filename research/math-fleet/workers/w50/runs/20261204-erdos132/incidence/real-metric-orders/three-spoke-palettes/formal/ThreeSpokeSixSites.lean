import ThreeSpokeSixSlots

namespace Erdos132.ThreeSpokeSixSlots
open Finset Erdos132.PlanarGram Erdos132.QuadraticPalette Erdos132.ThreeSpokeProfiles

noncomputable def lengthSq (s : ℝ) (x y : Plane) := s*sqDist x y
noncomputable def coord (s : ℝ) (o a x : Plane) :=
  lengthSq s x o+lengthSq s o a-lengthSq s x a

private theorem planar (s : ℝ) (o a b x y : Plane) :
    lengthSq s o b*(coord s o a x-coord s o a y)^2-
      (lengthSq s o a+lengthSq s o b-lengthSq s a b)*
      (coord s o a x-coord s o a y)*(coord s o b x-coord s o b y)+
      lengthSq s o a*(coord s o b x-coord s o b y)^2 =
      (4*lengthSq s o a*lengthSq s o b-
        (lengthSq s o a+lengthSq s o b-lengthSq s a b)^2)*lengthSq s x y := by
  simp only [coord,lengthSq,sqDist_coords]
  ring

structure Pins (s : ℝ) (h : Shape) (q : Bool) (o a b : Plane) : Prop where
  first : lengthSq s o a=ev (side h q)
  second : lengthSq s o b=ev (side h q)
  third : lengthSq s a b=ev (endSide h q)

structure Spoke (s : ℝ) (q : Bool) (o a b x : Plane) (p : Code) : Prop where
  fst : lengthSq s x o=ev (colour q p.1)
  snd : lengthSq s x a=ev (colour q p.2.1)
  thd : lengthSq s x b=ev (colour q p.2.2)

variable {s : ℝ} {h : Shape} {q : Bool} {o a b x y : Plane} {p z : Code}

private theorem coords (pins : Pins s h q o a b) (r : Spoke s q o a b x p) :
    coord s o a x=ev (U h q p) ∧ coord s o b x=ev (V h q p) := by
  constructor
  · simp only [coord,r.fst,pins.first,r.snd,U,map_add,map_sub]
  · simp only [coord,r.fst,pins.second,r.thd,V,map_add,map_sub]

private theorem eval_form (h : Shape) (q : Bool) (u v : K) :
    ev (form h q u v)=ev (side h q)*(ev u)^2-
      (ev (side h q)+ev (side h q)-ev (endSide h q))*ev u*ev v+ev (side h q)*(ev v)^2 := by
  simp only [form,cross,map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

private theorem eval_det (h : Shape) (q : Bool) :
    ev (det h q)=4*ev (side h q)*ev (side h q)-
      (ev (side h q)+ev (side h q)-ev (endSide h q))^2 := by
  simp only [det,cross,map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

theorem Spoke.valid (pins : Pins s h q o a b) (r : Spoke s q o a b x p) :
    eligible h q p=true := by
  apply decide_eq_true
  apply ev_inj
  rw [eval_form,map_mul,eval_det]
  obtain ⟨first,second⟩ := coords pins r
  have Z (u : Plane) : coord s o u o=0 := by simp [coord,lengthSq,sqDist]
  simpa only [pins.first,pins.second,pins.third,first,second,Z,sub_zero,r.fst] using planar s o a b x o

theorem Spoke.pair_identity (pins : Pins s h q o a b) (r : Spoke s q o a b x p)
    (t : Spoke s q o a b y z) :
    ev (form h q (U h q p-U h q z) (V h q p-V h q z))=ev (det h q)*lengthSq s x y := by
  rw [eval_form,map_sub,map_sub,eval_det]
  obtain ⟨fx,sx⟩ := coords pins r
  obtain ⟨fy,sy⟩ := coords pins t
  simpa only [pins.first,pins.second,pins.third,fx,sx,fy,sy] using planar s o a b x y

theorem Spoke.compatible (pins : Pins s h q o a b) (r : Spoke s q o a b x p)
    (t : Spoke s q o a b y z) {d : K} (mem : d∈five q) (sq : lengthSq s x y=ev d) :
    adjacent h q p z=true := by
  apply List.any_eq_true.mpr
  refine ⟨d,mem,decide_eq_true ?_⟩
  apply ev_inj
  rw [eval_form,map_sub,map_sub,map_mul,eval_det]
  obtain ⟨fx,sx⟩ := coords pins r
  obtain ⟨fy,sy⟩ := coords pins t
  simpa only [pins.first,pins.second,pins.third,fx,sx,fy,sy,sq] using planar s o a b x y

/-- A physical pairwise compatible outsider set embeds in Fin 6. There
is no bound assumed on its size and no prescribed child colouring. -/
theorem card_le_six (S : Finset Plane) (pins : Pins s h q o a b)
    (spokes : ∀x∈S,∃p:Code,Spoke s q o a b x p)
    (pairs : ∀x∈S,∀y∈S,x≠y→∃d∈five q,lengthSq s x y=ev d) : S.card≤6 := by
  classical
  choose label spec using (fun x : S=>spokes x x.property)
  let f (x : S) := bucket h q (label x)
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    obtain ⟨d,mem,sq⟩ := pairs _ x.property _ y.property (fun h=>ne (Subtype.ext h))
    exact slot_check h q (label x) (label y) ((spec x).valid pins) ((spec y).valid pins)
      (Spoke.compatible pins (spec x) (spec y) mem sq) eq
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

#print axioms Spoke.valid
#print axioms Spoke.compatible
#print axioms card_le_six
end Erdos132.ThreeSpokeSixSlots
