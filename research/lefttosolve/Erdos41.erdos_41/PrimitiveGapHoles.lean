module
prelude
public import PrimitiveGapExclusion
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.PrimitiveGapHoles
open ListTripleBridge PrimitiveGapExclusion

/-- All upper-minus-lower differences of a sorted finite row. -/
def differences : List Nat → List Nat
  | [] => []
  | a :: tail => tail.map (fun b => b-a) ++ differences tail

private theorem realizes (row : List Nat) (sorted : row.Pairwise (·<·))
    {d : Nat} (mem : d∈differences row) :
    ∃ a∈row, ∃ b∈row, a<b ∧ d=b-a := by
  induction row with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons a tail ih =>
    have more := List.pairwise_cons.mp sorted
    rcases List.mem_append.mp mem with head|rest
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp head
      exact ⟨a,.head _,b,.tail _ hb,more.1 _ hb,rfl⟩
    · obtain ⟨v,hv,w,hw,lt,eq⟩ := ih more.2 rest
      exact ⟨v,.tail _ hv,w,.tail _ hw,lt,eq⟩

private theorem same_low {P : Nat → Prop} (B : Unique P) {a b u v : Nat}
    (ha : P a) (hb : P b) (hu : P u) (hv : P v)
    (ab : a<b) (uv : u<v) (same : b-a=v-u) : a=u := by
  let d := b-a
  have e1 : a+d=b := by dsimp [d]; omega
  have e2 : u+d=v := by dsimp [d]; omega
  have result := rectangle B a u 0 d
    (by simpa only [Nat.add_zero] using ha) (e1.symm ▸ hb)
    (by simpa only [Nat.add_zero] using hu) (e2.symm ▸ hv)
  rcases result with eq|zero
  · exact eq
  · dsimp only [d] at zero
    omega

/-- Each positive gap of the row is realized by exactly one pair. -/
theorem distinct {P : Nat → Prop} (B : Unique P) (row : List Nat)
    (sorted : row.Pairwise (·<·)) (supported : ∀ x∈row,P x) :
    (differences row).Nodup := by
  induction row with
  | nil => exact List.nodup_nil
  | cons a tail ih =>
    have more := List.pairwise_cons.mp sorted
    have st (t : Nat) (ht : t∈tail) := supported t (.tail _ ht)
    apply List.nodup_append.mpr
    refine ⟨?_,ih more.2 st,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ more.2
      intro x y hx hy hxy eq
      have ax := more.1 x hx
      have ay := more.1 y hy
      omega
    · intro d hd e he eq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
      obtain ⟨u,hu,v,hv,uv,rfl⟩ := realizes tail more.2 he
      have hit := same_low B (supported a (.head _)) (st _ hb) (st _ hu)
        (st _ hv) (more.1 _ hb) uv eq
      have au := more.1 _ hu
      omega

theorem length_identity (row : List Nat) :
    2*(differences row).length + row.length = row.length*row.length := by
  induction row with
  | nil => rfl
  | cons a tail ih =>
    simp only [differences,List.length_append,List.length_map,List.length_cons,
      Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

/-- Every local pair supplies a distinct globally missing proper
four-site displacement. The list of holes can be any containing list. -/
theorem count {P : Nat → Prop} (B : Unique P) (row holes : List Nat)
    (sorted : row.Pairwise (·<·)) {x R : Nat}
    (localSites : ∀ a∈row, P a ∧ x≤a ∧ a≤x+R)
    (allHoles : ∀ d,0<d → d≤R → ¬Witness P d → d∈holes) :
    row.length*row.length ≤ 2*holes.length+row.length := by
  have inc : differences row ⊆ holes := by
    intro d hd
    obtain ⟨u,hu,v,hv,lt,rfl⟩ := realizes row sorted hd
    obtain ⟨pu,lo,ub⟩ := localSites u hu
    obtain ⟨pv,lv,hi⟩ := localSites v hv
    exact allHoles _ (by omega) (by omega)
      (fun w => excludes B w pu pv (by omega))
  have le := (distinct B row sorted (fun t ht => (localSites t ht).1)).length_le_of_subset inc
  have len := length_identity row
  omega
end Erdos41.PrimitiveGapHoles
#print axioms Erdos41.PrimitiveGapHoles.distinct
#print axioms Erdos41.PrimitiveGapHoles.length_identity
#print axioms Erdos41.PrimitiveGapHoles.count
