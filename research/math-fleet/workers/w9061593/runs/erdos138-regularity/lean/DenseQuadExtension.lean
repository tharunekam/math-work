import FourDifferenceAffine

namespace E138Regularity.Higher
open Classical

/-- Four common translates let a partial additive coordinate function define
each increment independently of its basepoint. -/
theorem extend_partial_additive_four_translates {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (D : Set G) (g : G → H)
    (add : ∀ x∈D, ∀ y∈D, x+y∈D → g (x+y)=g x+g y)
    (overlap : ∀ a b c d:G, ∃ v:G, v+a∈D ∧ v+b∈D ∧ v+c∈D ∧ v+d∈D)
    (hz : (0:G)∈D) : ∃ L:G →+ H, ∀ x∈D, L x=g x := by
  have gzero : g 0=0 := by
    have e := add 0 hz 0 hz (by simpa using hz)
    rw [zero_add] at e
    apply add_left_cancel (a:=g 0)
    simpa only [add_zero] using e.symm
  have pair (h:G) : ∃ v:G, v∈D ∧ v+h∈D := by
    obtain ⟨v,hv,hh,_,_⟩ := overlap 0 h 0 0
    exact ⟨v,by simpa using hv,hh⟩
  choose base baseD nextD using pair
  let F (h:G) := g (base h+h)-g (base h)
  have diff (h x:G) (hx:x∈D) (hx':x+h∈D) : F h=g (x+h)-g x := by
    obtain ⟨v,v0,vh,vb,vx⟩ := overlap 0 h (-(base h)) (-x)
    have hv : v∈D := by simpa using v0
    have translation (y:G) (hy:y∈D) (hy':y+h∈D) (vd:v+(-y)∈D) :
        g (y+h)-g y=g (v+h)-g v := by
      have eq₀ : y+(v+(-y))=v := by abel
      have eq₁ : (y+h)+(v+(-y))=v+h := by abel
      have A := add y hy (v+(-y)) vd (by rwa [eq₀])
      have B := add (y+h) hy' (v+(-y)) vd (by rwa [eq₁])
      rw [eq₀] at A
      rw [eq₁] at B
      rw [A,B]
      abel
    exact (translation (base h) (baseD h) (nextD h) vb).trans (translation x hx hx' vx).symm
  have addF (h k:G) : F (h+k)=F h+F k := by
    obtain ⟨v,v0,vh,vhk,_⟩ := overlap 0 h (h+k) 0
    have hv : v∈D := by simpa using v0
    have hw : (v+h)+k∈D := by simpa [add_assoc] using vhk
    rw [diff (h+k) v hv vhk, diff h v hv vh, diff k (v+h) vh hw, add_assoc v h k]
    abel
  let L : G →+ H := { toFun:=F, map_zero':=by simpa [F] using sub_self (g (base 0)), map_add':=addF }
  refine ⟨L,?_⟩
  intro x hx
  have e := diff x 0 hz (by simpa using hx)
  simpa [L,gzero] using e

theorem quad_output_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {S : Set G} {f:G → H} (law:IsAddFreimanHom 6 S Set.univ f)
    (q r:FiberQuad S) (same:q.input=r.input) : q.output f=r.output f := by
  let z : FiberQuad S := ⟨q.a,q.a,q.a,q.a⟩
  have ez : z.input=0 := by dsimp [z,FiberQuad.input]; abel
  have oz : z.output f=0 := by dsimp [z,FiberQuad.output]; abel
  have h := quad_outputs_add law q z r (by simpa [ez] using same)
  simpa [oz] using h

noncomputable def localQuadValue {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (S:Set G) (f:G → H) (x:G) : H := by
  classical exact if w : ∃ q:FiberQuad S, q.input=x then (Classical.choose w).output f else 0

theorem localQuadValue_spec {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {S:Set G} {f:G → H} (law:IsAddFreimanHom 6 S Set.univ f) (q:FiberQuad S) :
    localQuadValue S f q.input=q.output f := by
  classical
  have h : ∃ r:FiberQuad S, r.input=q.input := ⟨q,rfl⟩
  unfold localQuadValue
  rw [dif_pos h]
  exact quad_output_eq law _ _ (Classical.choose_spec h)

theorem quad_value_partial_additive {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {S:Set G} {f:G → H} (law:IsAddFreimanHom 6 S Set.univ f) (x y:G)
    (hx:∃ q:FiberQuad S,q.input=x) (hy:∃ q:FiberQuad S,q.input=y)
    (hz:∃ q:FiberQuad S,q.input=x+y) :
    localQuadValue S f (x+y)=localQuadValue S f x+localQuadValue S f y := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  obtain ⟨s,hs⟩ := hz
  have top : localQuadValue S f (q.input+r.input)=s.output f := by
    rw [←hs,localQuadValue_spec law s]
  rw [top,localQuadValue_spec law q,localQuadValue_spec law r]
  exact (quad_outputs_add law q r s hs.symm).symm

end E138Regularity.Higher
