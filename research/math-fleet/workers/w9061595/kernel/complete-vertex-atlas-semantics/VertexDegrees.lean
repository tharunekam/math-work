import VertexLinkForm

/-! Count incidences at the deleted vertex and among its former neighbors. -/
namespace EFL11.Cyclic.Vertex
open E19Star E19Enum EFL11.PaletteCheck
set_option maxRecDepth 100000

theorem old_degree_le (B : State) (valid : ∀ t ∈ B, t < 165) (x : Point) :
    degree (decodeState B) x ≤ oldDegree B x.val := by
  classical
  have equal : (decodeState B).filter (fun e => x ∈ e) =
      ((B.filter (fun t => includesVertex t x.val)).map decodeBlock).toFinset := by
    ext e
    simp only [decodeState,system,Finset.mem_filter,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,member⟩
      exact ⟨t,List.mem_filter.mpr ⟨ht,(includes_correct ⟨t,valid t ht⟩ x).2 member⟩,rfl⟩
    · rintro ⟨t,h,rfl⟩
      obtain ⟨ht,member⟩ := List.mem_filter.mp h
      exact ⟨⟨t,ht,rfl⟩,(includes_correct ⟨t,valid t ht⟩ x).1 member⟩
  change ((decodeState B).filter _).card ≤ _
  rw [equal]
  calc
    _ ≤ ((B.filter (fun t => includesVertex t x.val)).map decodeBlock).length := List.toFinset_card_le _
    _ = _ := by simp [oldDegree,includesVertex]

theorem degree_split (P : Family) (v x : Point) :
    degree P x = degree (avoid v P) x +
      ((P.filter (fun e => v ∈ e)).filter fun e => x ∈ e).card := by
  classical
  have eq1 : (avoid v P).filter (fun e => x ∈ e) =
      (P.filter (fun e => x ∈ e)).filter (fun e => v ∉ e) := by ext e; simp [avoid,and_comm,and_left_comm,and_assoc]
  have eq2 : (P.filter (fun e => v ∈ e)).filter (fun e => x ∈ e) =
      (P.filter (fun e => x ∈ e)).filter (fun e => v ∈ e) := by ext e; simp [and_comm,and_left_comm,and_assoc]
  unfold degree
  rw [eq1,eq2,Nat.add_comm,Finset.card_filter_add_card_filter_not]

theorem link_card_degree (n : Nat) (hn : n<11) (P : Family) (pack : packing P) :
    (pairsOf (linkMask n P)).length ≤ degree P (pointOf n) := by
  classical
  let ids := pairsOf (linkMask n P)
  have nd : ids.Nodup := List.Nodup.filter _ List.nodup_range
  have inj : Set.InjOn (starBlock n) (ids.toFinset : Set Nat) := by
    intro i hi j hj equal
    have I := (link_spec n P i).mp (List.mem_toFinset.mp hi)
    have J := (link_spec n P j).mp (List.mem_toFinset.mp hj)
    exact star_injective hn I.1 J.1 I.2.1 J.2.1 equal
  have sub : ids.toFinset.image (starBlock n) ⊆ P.filter (fun e => pointOf n ∈ e) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨((link_spec n P i).mp (List.mem_toFinset.mp hi)).2.2,by simp [starBlock]⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,List.toFinset_card_of_nodup nd] at le
  exact le

theorem overlap_le_one (P : Family) (pack : packing P) (u v : Point) (ne : u ≠ v) :
    ((P.filter fun e => v ∈ e).filter fun e => u ∈ e).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  by_contra diff
  obtain ⟨atE,eu⟩ := Finset.mem_filter.mp he
  obtain ⟨atF,fu⟩ := Finset.mem_filter.mp hf
  obtain ⟨eh,ev⟩ := Finset.mem_filter.mp atE
  obtain ⟨fh,fv⟩ := Finset.mem_filter.mp atF
  have linear := pack.2 e eh f fh diff
  have both := two_points _ _ ne _ _ eu ev fu fv
  omega

theorem new_degree_le (n : Nat) (hn:n<11) (P : Family) (active : on (n+1) P) (pack : packing P)
    (x : Point) (hx : x.val<n) :
    ((P.filter fun e => pointOf n ∈ e).filter fun e => x ∈ e).card ≤
      (if matchedAt (linkMask n P) x.val then 1 else 0) := by
  classical
  have different : x ≠ pointOf n := fun eqn => by
    have e := congrArg Fin.val eqn
    simp only [point_value n hn] at e
    omega
  by_cases hit : matchedAt (linkMask n P) x.val = true
  · simpa [hit] using overlap_le_one P pack x (pointOf n) different
  · rw [if_neg hit, Nat.le_zero]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨atE,ex⟩ := Finset.mem_filter.mp he
    obtain ⟨eP,ev⟩ := Finset.mem_filter.mp atE
    obtain ⟨i,hi,rfl⟩ := star_representation n hn P active pack e eP ev
    have I := (link_spec n P i).mp hi
    have O := edge_order ⟨i,I.1⟩
    change (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 at O
    apply hit
    apply List.any_eq_true.mpr
    refine ⟨i,hi,?_⟩
    simp only [starBlock,Finset.mem_insert,Finset.mem_singleton] at ex
    simp only [Bool.or_eq_true,beq_iff_eq]
    rcases ex with a|a|a
    · exact Or.inl ((point_value _ (by omega)).symm.trans (congrArg Fin.val a).symm)
    · exact Or.inr ((point_value _ (by omega)).symm.trans (congrArg Fin.val a).symm)
    · exact False.elim (different a)
end EFL11.Cyclic.Vertex
