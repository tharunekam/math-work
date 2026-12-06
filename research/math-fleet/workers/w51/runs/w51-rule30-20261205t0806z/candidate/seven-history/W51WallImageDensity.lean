import W51WallIntegerFibre

/-! Effective image density of the k-step forced Rule 30 map. Of the
2^(M+k) output words, the image of all 2^M finite inputs has density
tending to 4^(-k) for fixed k. The integer sandwich below gives the
error for every M and every temporal forcing, uniformly. -/
namespace W51.WallImageDensity

open W51.ForcedPacked W51.WallIntegerFibre W51.WallFibreExceptions

def outputs (w : Nat → Bool) (M k : Nat) : List Nat :=
  (List.range (2^(M+k))).filter (fun y =>
    (List.range (2^M)).any (fun x => rows w x k == y))

theorem output_spec (w : Nat → Bool) (M k y : Nat) :
    y∈outputs w M k ↔ ∃ x, x<2^M ∧ rows w x k=y := by
  simp only [outputs,List.mem_filter,List.mem_range,List.any_eq_true,beq_iff_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨x,hx,rfl⟩
    exact ⟨output_bound w M k x hx,x,hx,rfl⟩

private def rect (xs : List Nat) (d : Nat) :=
  xs.flatMap (fun x => (List.range d).map (fun i => (x,i)))

private theorem rect_mem (xs : List Nat) (d x i : Nat) :
    (x,i)∈rect xs d ↔ x∈xs ∧ i<d := by
  constructor
  · intro h
    obtain ⟨z,hz,hpair⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hpair
    have parts := Prod.mk.inj eq
    exact ⟨parts.1 ▸ hz,parts.2 ▸ List.mem_range.mp hj⟩
  · rintro ⟨hx,hi⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

private theorem rect_length (xs : List Nat) (d : Nat) :
    (rect xs d).length=xs.length*d := by
  induction xs with
  | nil => simp [rect]
  | cons x xs ih =>
    change (((List.range d).map (fun i => (x,i)))++rect xs d).length=(xs.length+1)*d
    rw [List.length_append,List.length_map,List.length_range,ih,Nat.add_mul,Nat.one_mul]
    omega

private theorem rect_nodup (xs : List Nat) (d : Nat) (unique : xs.Nodup) : (rect xs d).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.Pairwise.map (fun i => (x,i)) _ List.nodup_range
    intro a b ne eq
    exact ne (congrArg Prod.snd eq)
  · apply List.Pairwise.imp _ unique
    intro x y ne a ha b hb eq
    obtain ⟨i,_,hi⟩ := List.mem_map.mp ha
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst (hi.trans (eq.trans hj.symm)))

/-- A finite exact error bound. With 5k bits per block the exceptional
fraction of the output space is at most (1-2^(-5k))^m. -/
theorem image_sandwich (w : Nat → Bool) (M k m r : Nat) (positive : 0<k)
    (width : M+k=r+5*k*m) :
    2^M≤(outputs w M k).length*2^k ∧
    (outputs w M k).length*2^k≤2^M+(2^r*(2^(5*k)-1)^m)*2^k := by
  let A := (List.range (2^M)).map (label w k)
  let I := outputs w M k
  let B := bank (2^(5*k)) (missing k) (2^r) m
  let d := 2^k
  have na : A.Nodup := List.Pairwise.map (label w k)
    (fun _ _ ne eq => ne (label_injective w k eq)) List.nodup_range
  have ni : I.Nodup := List.Pairwise.filter _ List.nodup_range
  have left : A⊆rect I d := by
    intro p hp
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hp
    subst p
    exact (rect_mem I d _ _).mpr ⟨(output_spec w M k _).mpr ⟨x,List.mem_range.mp hx,rfl⟩,
      history_bound w k x⟩
  have right : rect I d⊆A++rect B d := by
    intro p hp
    obtain ⟨y,a⟩ := p
    obtain ⟨hy,ha⟩ := (rect_mem I d y a).mp hp
    by_cases listed : y∈B
    · exact List.mem_append_right _ ((rect_mem B d y a).mpr ⟨listed,ha⟩)
    · obtain ⟨x,hx,eq⟩ := (output_spec w M k y).mp hy
      subst y
      obtain ⟨z,hz,code⟩ := all_codes_bank w M k m r x positive width hx listed a ha
      exact List.mem_append_left _ (List.mem_map.mpr ⟨z,List.mem_range.mpr hz,code⟩)
  have h1 := na.length_le_of_subset left
  have h2 := (rect_nodup I d ni).length_le_of_subset right
  have al : A.length=2^M := by simp [A]
  have bl : B.length=2^r*(2^(5*k)-1)^m := bank_length _ _ _ _ (missing_bound _)
  rw [al,rect_length] at h1
  rw [rect_length,List.length_append,al,rect_length,bl] at h2
  exact ⟨h1,h2⟩

#print axioms output_spec
#print axioms image_sandwich
end W51.WallImageDensity
