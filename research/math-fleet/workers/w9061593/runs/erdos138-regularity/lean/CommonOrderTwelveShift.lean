import CommonMissingFiberShifts
import DifferenceLiftLaw

namespace E138Regularity.Higher
open Finset
open scoped Pointwise
open Classical

private theorem quad_contains_zero {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p)) (hS:S.Nonempty) :
    (0:ZMod p)∈quadDomain S := by
  obtain ⟨o,ho⟩ := hS
  let a:(S:Set (ZMod p)) := ⟨o,ho⟩
  let q:FiberQuad (S:Set (ZMod p)) := ⟨a,a,a,a⟩
  exact Finset.mem_filter.mpr ⟨mem_univ _,⟨q,by dsimp [q,a,FiberQuad.input];abel⟩⟩

theorem two_quads_in_difference_quad {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p)) :
    quadDomain S+quadDomain S ⊆ quadDomain (S-S) := by
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp ht
  obtain ⟨q,eq⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨r,er⟩ := (Finset.mem_filter.mp hy).2
  let d (a b:(S:Set (ZMod p))) : ((S-S):Set (ZMod p)) :=
    ⟨a.val-b.val,Finset.sub_mem_sub a.property b.property⟩
  let z:FiberQuad ((S-S):Set (ZMod p)) := ⟨d q.a q.c,d q.b q.d,d r.c r.a,d r.d r.b⟩
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _,z,?_⟩
  rw [←eq,←er]
  dsimp [z,d,FiberQuad.input]
  abel

/-- Higher Freiman order supplies a stricter bound on the *original*
quadruple-difference domain of every genuinely nonaffine frequency fiber. -/
theorem order_twelve_nonaffine_quad_cap {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p))
    (hS:S.Nonempty) (f:ZMod p→ZMod p) (law:IsAddFreimanHom 12 (S:Set (ZMod p)) Set.univ f)
    (bad:¬ ∃ a b:ZMod p, ∀ x∈S, f x=a*x+b) :
    3*(quadDomain S).card≤p+2 := by
  classical
  obtain ⟨g,glaw,spec⟩ := freiman_difference_lift S f 6 (by decide) law
  obtain ⟨o,ho⟩ := hS
  have tz : (0:ZMod p)∈S-S := by simpa using Finset.sub_mem_sub ho ho
  have capped : 3*(quadDomain (S-S)).card≤2*p+1 := by
    by_contra! dense
    obtain ⟨a,b,aff⟩ := scalar_affine_of_large_quad_domain (S-S) ⟨0,tz⟩ g glaw dense
    have g0:g 0=0 := by simpa using spec o ho o ho
    have b0:b=0 := by simpa [g0] using (aff 0 tz).symm
    apply bad
    refine ⟨a,f o-a*o,?_⟩
    intro x hx
    have h := (spec x hx o ho).symm.trans (aff (x-o) (Finset.sub_mem_sub hx ho))
    rw [b0,add_zero] at h
    calc
      f x = (f x-f o)+f o := by ring
      _ = a*x+(f o-a*o) := by rw [h];ring
  have non : (quadDomain S).Nonempty := ⟨0,quad_contains_zero S ⟨o,ho⟩⟩
  have grow := ZMod.cauchy_davenport (Fact.out : p.Prime) non non
  have sub := Finset.card_le_card (two_quads_in_difference_quad S)
  have pp := (Fact.out : p.Prime).two_le
  omega

/-- A *single* nonzero physical increment, shared between the two bad coordinate
directions, is missing from both fourth-difference domains on a third of contexts. -/
theorem common_increment_order_twelve {p:ℕ} [Fact p.Prime]
    {A:Type*} [DecidableEq A] (T:Finset A) (SX SY:A→Finset (ZMod p))
    (fx fy:A→ZMod p→ZMod p)
    (nonX:∀ t∈T,(SX t).Nonempty) (nonY:∀ t∈T,(SY t).Nonempty)
    (lawX:∀ t∈T,IsAddFreimanHom 12 (SX t:Set (ZMod p)) Set.univ (fx t))
    (lawY:∀ t∈T,IsAddFreimanHom 12 (SY t:Set (ZMod p)) Set.univ (fy t))
    (badX:∀ t∈T,¬ ∃ a b:ZMod p, ∀ x∈SX t, fx t x=a*x+b)
    (badY:∀ t∈T,¬ ∃ a b:ZMod p, ∀ x∈SY t, fy t x=a*x+b) :
    ∃ q:ZMod p, q≠0 ∧ T.card≤3*(T.filter
      (fun t=>q∉quadDomain (SX t) ∧ q∉quadDomain (SY t))).card := by
  classical
  let C := univ.erase (0:ZMod p)
  let M (t:A) := (quadDomain (SX t)∪quadDomain (SY t))ᶜ
  have hC : C.Nonempty := ⟨1,Finset.mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  have sub (t:A) (ht:t∈T) : M t⊆C := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (Finset.mem_compl.mp hq) (Finset.mem_union_left _ (quad_contains_zero _ (nonX t ht)))
  have big (t:A) (ht:t∈T) : C.card≤3*(M t).card := by
    let D := quadDomain (SX t)
    let E := quadDomain (SY t)
    have xcap : 3*D.card≤p+2 := order_twelve_nonaffine_quad_cap _ (nonX t ht) _ (lawX t ht) (badX t ht)
    have ycap : 3*E.card≤p+2 := order_twelve_nonaffine_quad_cap _ (nonY t ht) _ (lawY t ht) (badY t ht)
    have inter : 0<(D∩E).card := Finset.card_pos.mpr ⟨0,Finset.mem_inter.mpr
      ⟨quad_contains_zero _ (nonX t ht),quad_contains_zero _ (nonY t ht)⟩⟩
    have un := Finset.card_union_add_card_inter D E
    have rest : (M t).card=p-(D∪E).card := by dsimp [M,D,E];rw [Finset.card_compl,ZMod.card]
    have cc:C.card=p-1 := by simp [C,ZMod.card]
    rw [rest,cc]
    omega
  obtain ⟨q,hq,many⟩ := exists_common_fiber_choice T C hC M sub big
  exact ⟨q,(Finset.mem_erase.mp hq).1,by simpa [M] using many⟩

end E138Regularity.Higher