import DenseDifferenceCauchy

namespace E138Regularity.Higher
open Finset
open scoped Pointwise
open Classical

private noncomputable def backwardsShift {p:ℕ} [Fact p.Prime] (D:Finset (ZMod p)) (h:ZMod p) :=
  D.map (Equiv.addRight (-h)).toEmbedding

private theorem backwards_mem {p:ℕ} [Fact p.Prime] (D:Finset (ZMod p)) (h x:ZMod p) :
    x∈backwardsShift D h ↔ x+h∈D := by
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := Finset.mem_map.mp hx
    change y+(-h)=x at eq
    rw [←eq]
    simpa using hy
  · intro hx
    apply Finset.mem_map.mpr
    exact ⟨x+h,hx,by change x+h+(-h)=x; abel⟩

private theorem backwards_card {p:ℕ} [Fact p.Prime] (D:Finset (ZMod p)) (h:ZMod p) :
    (backwardsShift D h).card=D.card := Finset.card_map _

/-- A partial additive function on more than (2p+1)/3 elements containing zero
extends uniquely in increments to all of the ambient prime cyclic group. -/
theorem extend_dense_prime_partial {p:ℕ} [Fact p.Prime] {H:Type*} [AddCommGroup H]
    (D:Finset (ZMod p)) (g:ZMod p→H) (hz:(0:ZMod p)∈D)
    (add : ∀ x∈D, ∀ y∈D, x+y∈D → g (x+y)=g x+g y)
    (density : 2*p+1<3*D.card) :
    ∃ L:ZMod p →+ H, ∀ x∈D, L x=g x := by
  classical
  let V (h:ZMod p) := D∩backwardsShift D h
  have inside (h x:ZMod p) : x∈V h ↔ x∈D ∧ x+h∈D := by
    simp only [V,Finset.mem_inter,backwards_mem]
  have dcap : D.card≤p := by simpa using Finset.card_le_univ D
  have large (h:ZMod p) : p+1<D.card+(V h).card := by
    have e := Finset.card_union_add_card_inter D (backwardsShift D h)
    have c := Finset.card_le_univ (D∪backwardsShift D h)
    rw [ZMod.card] at c
    rw [backwards_card] at e
    dsimp [V]
    omega
  have witnesses (h:ZMod p) : ∃ x, x∈V h :=
    Finset.card_pos.mp (by have := large h; omega)
  choose base hbase using witnesses
  let F (h:ZMod p) := g (base h+h)-g (base h)
  have diff (h x:ZMod p) (hx:x∈D) (xh:x+h∈D) : F h=g (x+h)-g x :=
    constant_on_large_origin_set D (V h) g h add
      (fun w hw => (inside h w).mp hw) (large h) x (base h) ((inside h x).mpr ⟨hx,xh⟩) (hbase h)
  have triple (h k:ZMod p) : ∃ x:ZMod p, x∈D ∧ x+h∈D ∧ x+(h+k)∈D := by
    let E := backwardsShift D (h+k)
    have e := Finset.card_union_add_card_inter (V h) E
    have c := Finset.card_le_univ (V h∪E)
    rw [ZMod.card] at c
    have ec : E.card=D.card := backwards_card _ _
    have nz : 0<((V h)∩E).card := by have := large h; omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp nz
    obtain ⟨hV,hE⟩ := Finset.mem_inter.mp hx
    obtain ⟨h₀,h₁⟩ := (inside h x).mp hV
    exact ⟨x,h₀,h₁,(backwards_mem D (h+k) x).mp hE⟩
  have addF (h k:ZMod p) : F (h+k)=F h+F k := by
    obtain ⟨v,hv,vh,vhk⟩ := triple h k
    rw [diff (h+k) v hv vhk, diff h v hv vh, diff k (v+h) vh (by simpa [add_assoc] using vhk)]
    simp only [add_assoc v h k]
    abel
  have gz : g 0=0 := by
    have e := add 0 hz 0 hz (by simpa using hz)
    rw [zero_add] at e
    apply add_left_cancel (a:=g 0)
    simpa only [add_zero] using e.symm
  let L : ZMod p →+ H := {toFun:=F, map_zero':=by simp [F], map_add':=addF}
  refine ⟨L,?_⟩
  intro x hx
  have e := diff x 0 hz (by simpa using hx)
  simpa [L,gz] using e

noncomputable def quadDomain {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p)) : Finset (ZMod p) := by
  classical exact univ.filter (fun x => ∃ q:FiberQuad (S:Set (ZMod p)), q.input=x)

theorem scalar_affine_of_large_quad_domain {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p))
    (hS:S.Nonempty) (f:ZMod p→ZMod p) (law:IsAddFreimanHom 6 (S:Set (ZMod p)) Set.univ f)
    (dense:2*p+1<3*(quadDomain S).card) :
    ∃ a b:ZMod p, ∀ x∈S, f x=a*x+b := by
  classical
  obtain ⟨o,ho⟩ := hS
  let D := quadDomain S
  let g := localQuadValue (S:Set (ZMod p)) f
  have hits (x:ZMod p) : x∈D ↔ ∃ q:FiberQuad (S:Set (ZMod p)),q.input=x := by simp [D,quadDomain]
  let base : (S:Set (ZMod p)) := ⟨o,ho⟩
  let z : FiberQuad (S:Set (ZMod p)) := ⟨base,base,base,base⟩
  have ez : z.input=0 := by dsimp [z,base,FiberQuad.input]; abel
  have gz : (0:ZMod p)∈D := (hits 0).mpr ⟨z,ez⟩
  obtain ⟨L,agrees⟩ := extend_dense_prime_partial D g gz
    (fun x hx y hy hxy => quad_value_partial_additive law x y ((hits x).mp hx) ((hits y).mp hy) ((hits _).mp hxy)) dense
  refine ⟨L 1, f o-L o, ?_⟩
  intro x hx
  let q : FiberQuad (S:Set (ZMod p)) := ⟨⟨x,hx⟩,base,base,base⟩
  have iq : q.input=x-o := by dsimp [q,base,FiberQuad.input]; abel
  have oq : q.output f=f x-f o := by dsimp [q,base,FiberQuad.output]; abel
  have e := agrees q.input ((hits _).mpr ⟨q,rfl⟩)
  change L q.input=localQuadValue (S:Set (ZMod p)) f q.input at e
  rw [localQuadValue_spec law q,oq,iq,map_sub] at e
  have nx : x.val • (1:ZMod p)=x := by simp [nsmul_eq_mul,ZMod.natCast_zmod_val]
  have lx := congrArg L nx
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val] at lx
  calc
    f x = (f x-f o)+f o := by abel
    _ = L x+(f o-L o) := by rw [←e]; abel
    _ = L 1*x + (f o-L o) := by rw [←lx, mul_comm x]

end E138Regularity.Higher
