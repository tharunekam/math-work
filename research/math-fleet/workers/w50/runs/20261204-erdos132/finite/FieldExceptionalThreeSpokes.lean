import FieldExceptionalAppend
import FieldExceptionalBlocked
import MaximalRootSignatures
import FieldCatalogueEmbedding
import ExceptionalResolvedScores6

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables.CatalogueWord (Listed core_card)
open Erdos132.PatternRestriction (Colouring Realizable Embedding)
open Erdos132.Coverage (packed)
open Erdos132.Coverage.Catalogue (Id codes)
open Signature Signature.Data Leaves

def Star {n : Nat} (x : Nat → Plane) (R : Nat → ℝ) (p : Plane) (s : Nat) : Prop :=
  ∀ i : Fin n,dist p (x i.val)=R (Leaves.digit 3 s i.val)

def SingleAlternatives (n w : Nat) (m : Fin n) (t : Nat) (pool : List Nat) : Prop :=
  ∃ st,(Blocked n (one n w st) ∨ st∈pool) ∧
    ∀ i : Fin n,Leaves.digit 3 st i.val=spoke m.val t i.val

/-- Three physically distinct singletons yield three distinct retained star
words, since no two plane points have the same distances to a four-distance
six-site core. Their ranks can be ordered before reading the pair links. -/
theorem select_three {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : ElevenCoreContext A 6 x R) (cap : ∀ C⊆A,avoids C (R 4) → C.card≤6)
    (classes : ∀ d : Colouring 6 4,Realizable d →
      ∃ j : Id,Listed 6 j ∧ Nonempty (Embedding (packed 6 (codes j)) d))
    {w : Nat} (valid : ∀ i j : Fin 6,i≠j → old w i j<4)
    (base : ∀ i j : Fin 6,i≠j → dist (x i.val) (x j.val)=R (old w i j))
    (accepted : Nat → List Nat) (pool : List Nat)
    (recognize : ∀ m : Fin 6,∀ t<1024,score (replaced w m t)∈scores6 → t∈accepted m.val)
    (alternatives : ∀ m : Fin 6,∀ t∈accepted m.val,SingleAlternatives 6 w m t pool) :
    ∃ (a b c : Fin pool.length) (p q r : Plane), a<b ∧ b<c ∧
      p∈A ∧ q∈A ∧ r∈A ∧ p∉physicalCore 6 x ∧ q∉physicalCore 6 x ∧ r∉physicalCore 6 x ∧
      p≠q ∧ p≠r ∧ q≠r ∧ Star (n:=6) x R p (pool.get a) ∧ Star (n:=6) x R q (pool.get b) ∧
      Star (n:=6) x R r (pool.get c) := by
  classical
  let B := physicalCore 6 x
  let S := (A\B).filter (fun p => (B.filter (fun b => dist p b=R 4)).card=1)
  have low := singleton_floor ctx.inSet ctx.maximal ctx.size ctx.rare
  rw [core_card ctx] at low
  have three : 2<S.card := by change 2<((A\physicalCore 6 x).filter _).card; omega
  let palette := (Finset.range 4).image R
  have small : palette.card≤4 := by simpa [palette] using (Finset.card_image_le (s:=Finset.range 4) (f:=R))
  have separates : Function.Injective (fun u : Plane => fun v : B => dist u (v : Plane)) := by
    apply Erdos132.MaximalRootSignatures.distinguish B palette
    · intro p hp q hq ne
      obtain ⟨i,hi,rfl⟩ := mem_physicalCore.mp hp
      obtain ⟨j,hj,rfl⟩ := mem_physicalCore.mp hq
      let a : Fin 6 := ⟨i,hi⟩
      let b : Fin 6 := ⟨j,hj⟩
      have distinct : a≠b := fun eq => ne (congrArg (fun z : Fin 6 => x z.val) eq)
      exact Finset.mem_image.mpr ⟨old w a b,Finset.mem_range.mpr (valid a b distinct),(base a b distinct).symm⟩
    · have cardB : B.card=6 := core_card ctx
      omega
  have indexed (p : Plane) (hp : p∈S) : ∃ a : Fin pool.length,Star (n:=6) x R p (pool.get a) := by
    obtain ⟨outside,single⟩ := Finset.mem_filter.mp hp
    obtain ⟨pin,pout⟩ := Finset.mem_sdiff.mp outside
    obtain ⟨m,t,bt,star⟩ := singleton_spokes (n:=5) ctx pin pout single
    obtain ⟨f,mem,edges⟩ := replacement_chart ctx pin pout w m t base star
    have scoreOK := classified_score ctx cap classes scores6 resolve6 f mem (replaced w m t)
      (replaced_comm w m t) (fun _ _ h => replaced_short valid m t h) edges
    obtain ⟨st,kind,vals⟩ := alternatives m t (recognize m t bt scoreOK)
    have phys (i : Fin 6) : dist p (x i.val)=R (Leaves.digit 3 st i.val) := by
      rw [vals i]
      exact star i
    rcases kind with bad|kept
    · obtain ⟨sites,mem,marked⟩ := one_actual ctx pin pout base phys
      exact (bad ctx cap sites mem marked).elim
    · obtain ⟨a,eq⟩ := List.mem_iff_get.mp kept
      exact ⟨a,eq.symm ▸ phys⟩
  let rank (p : S) := Classical.choose (indexed p.val p.property)
  have property (p : S) : Star (n:=6) x R p.val (pool.get (rank p)) := Classical.choose_spec (indexed p.val p.property)
  have inj : Function.Injective rank := by
    intro p q eq
    apply Subtype.ext
    apply separates
    funext v
    obtain ⟨i,hi,vv⟩ := mem_physicalCore.mp v.property
    have ep := property p ⟨i,hi⟩
    have eq' := property q ⟨i,hi⟩
    rw [eq] at ep
    simpa only [vv] using ep.trans eq'.symm
  obtain ⟨u,v,z,hu,hv,hz,uv,uz,vz⟩ := Finset.two_lt_card_iff.mp three
  let u' : S := ⟨u,hu⟩
  let v' : S := ⟨v,hv⟩
  let z' : S := ⟨z,hz⟩
  have sort (a b c : S) (ab : rank a<rank b) (bc : rank b<rank c) :
      ∃ (i j k : Fin pool.length) (p q r : Plane),i<j ∧ j<k ∧
      p∈A ∧ q∈A ∧ r∈A ∧ p∉physicalCore 6 x ∧ q∉physicalCore 6 x ∧ r∉physicalCore 6 x ∧
      p≠q ∧ p≠r ∧ q≠r ∧ Star (n:=6) x R p (pool.get i) ∧ Star (n:=6) x R q (pool.get j) ∧
      Star (n:=6) x R r (pool.get k) := by
    have h (p : S) := Finset.mem_sdiff.mp (Finset.mem_filter.mp p.property).1
    have dif {a b : S} (ord : rank a<rank b) : a.val≠b.val :=
      fun eq => ord.ne (congrArg rank (Subtype.ext eq))
    exact ⟨rank a,rank b,rank c,a.val,b.val,c.val,ab,bc,(h a).1,(h b).1,(h c).1,
      (h a).2,(h b).2,(h c).2,dif ab,dif (ab.trans bc),dif bc,property a,property b,property c⟩
  have ab : rank u'≠rank v' := fun h => uv (congrArg Subtype.val (inj h))
  have ac : rank u'≠rank z' := fun h => uz (congrArg Subtype.val (inj h))
  have bc : rank v'≠rank z' := fun h => vz (congrArg Subtype.val (inj h))
  rcases lt_or_gt_of_ne ab with a|a <;> rcases lt_or_gt_of_ne ac with b|b <;> rcases lt_or_gt_of_ne bc with c|c
  all_goals first | exact sort _ _ _ a c | exact sort _ _ _ b c | exact sort _ _ _ a b |
    exact sort _ _ _ b a | exact sort _ _ _ c a | exact sort _ _ _ c b | omega

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.select_three
