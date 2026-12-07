import W868Draft.TriangleSplitting

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace W868.ContinuumLinkPacking

open Filter W868.TracePrecolouring W868.TriangleSplitting

abbrev RealCode := ℕ → Bool

/-- An unequal ordered pair receives a differing bit and the value at its first end. -/
private noncomputable def cut (a b : RealCode) : Option (ℕ × Bool) := by
  classical
  exact if e : ∃ n, a n ≠ b n then some (e.choose, a e.choose) else none

private theorem cut_none {a b : RealCode} (h : cut a b = none) : a = b := by
  classical
  unfold cut at h
  split at h
  · contradiction
  · rename_i no
    exact funext fun n => Classical.byContradiction (fun ne => no ⟨n,ne⟩)

private theorem cut_some {a b : RealCode} {n : ℕ} {v : Bool}
    (h : cut a b = some (n,v)) : a n = v ∧ b n ≠ v := by
  classical
  unfold cut at h
  split at h
  · rename_i different
    have pair := Option.some.inj h
    have ix := congrArg Prod.fst pair
    have bit := congrArg Prod.snd pair
    change different.choose = n at ix
    change a different.choose = v at bit
    subst n
    exact ⟨bit, fun wrong => different.choose_spec (bit.trans wrong.symm)⟩
  · contradiction

private theorem aligned {a b c : RealCode} (same : cut a b = cut b c) :
    a = b ∧ b = c := by
  cases h : cut a b with
  | none => exact ⟨cut_none h, cut_none (same.symm.trans h)⟩
  | some w =>
    rcases w with ⟨n,v⟩
    exact False.elim ((cut_some h).2 (cut_some (same.symm.trans h)).1)

variable {I : Type*} [LinearOrder I]

/-- The increasing edge x,y survives the arbitrary left-end test p in the link at z. -/
def Active (G : SimpleGraph I) (p : I → I → ℕ) (z x y : I) : Prop :=
  x < y ∧ y < z ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ p x y = p x z

/-- The real-code fibres give continuum many disjoint subsets. Every countable vertex
colouring has a monochromatic surviving edge in each fibre. -/
def Packed (G : SimpleGraph I) (p : I → I → ℕ) (z : I) : Prop :=
  ∃ tag : I → RealCode, ∀ r : RealCode, ∀ q : I → ℕ,
    ∃ x y, Active G p z x y ∧ tag x = r ∧ tag y = r ∧ q x = q y

private def GoodChoice (G : SimpleGraph I) (p : I → I → ℕ) (z : I)
    (tag : I → RealCode) (k : RealCode × (I → ℕ)) : Prop :=
  ∀ x y, Active G p z x y → tag x = k.1 → tag y = k.1 → k.2 x ≠ k.2 y

private noncomputable def chooseLocal (G : SimpleGraph I) (p : I → I → ℕ) (z : I)
    (tag : I → RealCode) : RealCode × (I → ℕ) := by
  classical
  exact if e : ∃ k, GoodChoice G p z tag k then e.choose else (fun _ => false,fun _ => 0)

private theorem chooseLocal_good (G : SimpleGraph I) (p : I → I → ℕ) (z : I)
    (tag : I → RealCode) (deficient : ¬ Packed G p z) :
    GoodChoice G p z tag (chooseLocal G p z tag) := by
  classical
  have existsChoice : ∃ k, GoodChoice G p z tag k := by
    by_contra absent
    apply deficient
    refine ⟨tag, fun r q => ?_⟩
    by_contra noEdge
    exact absent ⟨(r,q),fun x y edge tx ty eq => noEdge ⟨x,y,edge,tx,ty,eq⟩⟩
  unfold chooseLocal
  split
  · exact Classical.choose_spec _
  · contradiction

private def earlier (z : I) (prev : ∀ x, x < z → RealCode × (I → ℕ)) (x : I) : RealCode :=
  if hx : x < z then (prev x hx).1 else fun _ => false

/-- Transfinite recursion chooses a common real tag and a local proper colouring
at every point whose surviving link lacks the required packing. -/
private theorem diagonal (wf : WellFounded ((· < ·) : I → I → Prop))
    (G : SimpleGraph I) (p : I → I → ℕ) :
    ∃ L : I → RealCode × (I → ℕ), ∀ z, ¬ Packed G p z →
      ∀ x y, Active G p z x y → (L x).1 = (L z).1 → (L y).1 = (L z).1 →
        (L z).2 x ≠ (L z).2 y := by
  classical
  let step (z : I) (prev : ∀ x, x < z → RealCode × (I → ℕ)) :=
    chooseLocal G p z (earlier z prev)
  let L : I → RealCode × (I → ℕ) := wf.fix step
  refine ⟨L, ?_⟩
  intro z bad x y edge tx ty
  let tag := earlier z (fun i _ => L i)
  have eq : L z = chooseLocal G p z tag := wf.fix_eq step z
  have good := chooseLocal_good G p z tag bad
  rw [← eq] at good
  exact good x y edge (by simpa [tag,earlier,edge.1.trans edge.2.1] using tx)
    (by simpa [tag,earlier,edge.2.1] using ty)

/-- The maximum of almost every triangle has a continuum packing, for every left-end
test, measured in the very same common ultrafilter that witnesses noncoverability. -/
theorem packed_at_maximum (wf : WellFounded ((· < ·) : I → I → Prop))
    (G : SimpleGraph I) (U : Ultrafilter (I × I × I))
    (all : ∀ l r : I → I → ℕ, agreement G l r ∈ U) (p : I → I → ℕ) :
    {t : I × I × I | Packed G p t.2.2} ∈ U := by
  classical
  obtain ⟨L,good⟩ := diagonal wf G p
  let raw (x y : I) := ((p x y,(L y).2 x),cut (L x).1 (L y).1)
  let c (x y : I) := Encodable.encode (raw x y)
  by_contra absent
  have bad := Ultrafilter.compl_mem_iff_notMem.mpr absent
  obtain ⟨⟨x,y,z⟩,tests,deficient⟩ := Filter.nonempty_of_mem
    (inter_mem (all c (fun v u => c u v)) bad)
  obtain ⟨xy,yz,e,f,g,left,right⟩ := tests
  have l : raw x y = raw x z := Encodable.encode_injective left
  have r : raw x z = raw y z := Encodable.encode_injective right
  have ll : p x y = p x z := congrArg (fun a => a.1.1) l
  have rr : (L z).2 x = (L z).2 y := congrArg (fun a => a.1.2) r
  have bits : cut (L x).1 (L y).1 = cut (L y).1 (L z).1 := congrArg Prod.snd (l.trans r)
  have tags := aligned bits
  exact good z deficient x y ⟨xy,yz,e,f,g,ll⟩ (tags.1.trans tags.2) tags.2 rr

/-- Exact arbitrary-colour criterion in terms of continuum many disjoint
uncountably chromatic pieces of a single surviving backward link. -/
theorem noncover_iff_packed (wf : WellFounded ((· < ·) : I → I → Prop))
    (G : SimpleGraph I) : ¬ Covered G ↔ ∀ p : I → I → ℕ, ∃ z, Packed G p z := by
  constructor
  · intro noncover p
    obtain ⟨U,all⟩ := (noncover_iff_one_ultrafilter G).mp noncover
    obtain ⟨t,yes⟩ := Filter.nonempty_of_mem (packed_at_maximum wf G U all p)
    exact ⟨t.2.2,yes⟩
  · rintro many ⟨c,safe⟩
    obtain ⟨z,tag,pieces⟩ := many c
    obtain ⟨x,y,edge,_,_,eq⟩ := pieces (fun _ => false) (fun x => c x z)
    obtain ⟨_,_,xy,xz,yz,left⟩ := edge
    exact safe.noTri x y z (c x z) xy xz yz left rfl eq.symm

end W868.ContinuumLinkPacking

#print axioms W868.ContinuumLinkPacking.packed_at_maximum
#print axioms W868.ContinuumLinkPacking.noncover_iff_packed
