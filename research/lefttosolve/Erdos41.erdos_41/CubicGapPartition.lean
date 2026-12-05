module
prelude
public import CubicGapCharge

@[expose] public section
namespace Erdos41.CubicGapPartition
open CrossingBoxes CrossingHorizon CubicHeightExcess WideDyadicHarmonic CubicGapCharge WideEmptyStarts
open CubicDeletionBox (pick pick_mem pick_nodup)

theorem bracket (f : Nat → Nat) (inc : Increasing f) (m n x : Nat) (before : f m<x) (after : x≤f n) :
    ∃j,m≤j ∧ j<n ∧ f j<x ∧ x≤f (j+1) := by
  induction n with
  | zero =>
    have below := mono inc (Nat.zero_le m)
    omega
  | succ n ih =>
    by_cases early : x≤f n
    · obtain ⟨j,mj,jn,lo,top⟩ := ih early
      exact ⟨j,mj,by omega,lo,top⟩
    · have mn : m≤n := by
        apply Classical.byContradiction
        intro wrong
        have below := mono inc (i:=n+1) (j:=m) (by omega)
        omega
      exact ⟨n,mn,Nat.lt_succ_self _,by omega,after⟩

theorem interval (f : Nat → Nat) (j h k : Nat)
    (before : f j<k^3) (after : k^3≤f (j+1))
    (miss : empty (fun x => ∃i,f i=x) h k) :
    floorBase f j≤k ∧ k+h≤height (f (j+1)) := by
  have left := (floor_spec (f j)).1
  have right := (floor_spec (f (j+1))).2
  have hit := miss (f (j+1)) ⟨j+1,rfl⟩ after
  constructor
  · apply Classical.byContradiction
    intro wrong
    have cmp := Nat.pow_le_pow_left (show k≤height (f j) by dsimp [floorBase] at wrong; omega) 3
    omega
  · apply Classical.byContradiction
    intro wrong
    have cmp := Nat.pow_le_pow_left (show height (f (j+1))+1≤k+h by omega) 3
    omega

noncomputable def selected (m n K : Nat) (f : Nat → Nat) :=
  pick (fun j => m≤j ∧ K*(rank j)^2<gap f j) (List.range n)

theorem selected_mem {m n K j : Nat} {f : Nat → Nat} :
    j∈selected m n K f ↔ m≤j ∧ j<n ∧ K*(rank j)^2<gap f j := by
  rw [selected,pick_mem,List.mem_range]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩

/-- Transfer any finite nodup collection of h-empty cubic starts to the
rank tail on [m,n), at an arbitrary reciprocal cutoff T. -/
theorem transfer (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (m n K h T : Nat) (big : 54*K+1≤h) (xs : List Nat) (nd : xs.Nodup)
    (bounds : ∀k∈xs,f m<k^3 ∧ k^3≤f n ∧ empty (fun x => ∃i,f i=x) h k) :
    measure xs (fun k => T/k)≤measure (selected m n K f) (fun j => (486*T*gap f j)/(rank j)^3) := by
  classical
  let js := selected m n K f
  let eligible := fun k j => m≤j ∧ j<n ∧ floorBase f j≤k ∧ k+h≤height (f (j+1))
  have has (k : Nat) (hk : k∈xs) : ∃j,eligible k j := by
    obtain ⟨lo,hi,miss⟩ := bounds k hk
    obtain ⟨j,mj,jn,b,t⟩ := bracket f inc m n (k^3) lo hi
    exact ⟨j,mj,jn,interval f j h k b t miss⟩
  let tag := fun k => if w : ∃j,eligible k j then Classical.choose w else n
  have tag_spec (k : Nat) (hk : k∈xs) : eligible k (tag k) := by
    simpa only [tag,dif_pos (has k hk)] using Classical.choose_spec (has k hk)
  let fibers := fun j => pick (fun k => tag k=j) xs
  have hits (j k : Nat) (hk : k∈fibers j) : eligible k j := by
    obtain ⟨hx,eq⟩ := pick_mem.mp hk
    exact eq ▸ tag_spec k hx
  have width_for (k j : Nat) (w : eligible k j) : 2≤span f j ∧ 54*K<span f j := by
    obtain ⟨_,_,lo,hi⟩ := w
    dsimp only [floorBase] at lo
    dsimp only [CubicGapCharge.span]
    omega
  have tag_in (k : Nat) (hk : k∈xs) : tag k∈js := by
    have w := tag_spec k hk
    have s := width_for k (tag k) w
    exact selected_mem.mpr ⟨w.1,w.2.1,threshold f inc valid (tag k) K s.1 s.2⟩
  let src := family xs (fun k => List.range (T/k))
  let rows := fun j => family (fibers j) (fun k => List.range (T/k))
  let dst := family js rows
  let code := fun a : Nat×Nat => (tag a.1,a.1,a.2)
  have inject := CubicDeletionCode.injection src dst code (distinct_family nd (fun _ _ => List.nodup_range))
    (by
      rintro ⟨k,t⟩ hkt
      obtain ⟨hk,ht⟩ := mem_family.mp hkt
      exact mem_family.mpr ⟨tag_in k hk,mem_family.mpr ⟨pick_mem.mpr ⟨hk,rfl⟩,ht⟩⟩)
    (fun _ _ _ _ eq => congrArg Prod.snd eq)
  have srcLen : src.length=measure xs (fun k => T/k) := by
    rw [family_measure]; exact measure_congr _ _ _ (fun _ _ => List.length_range)
  have pointwise (j : Nat) : (rows j).length≤(486*T*gap f j)/(rank j)^3 := by
    have length : (rows j).length=measure (fibers j) (fun k => T/k) := by
      rw [family_measure]; exact measure_congr _ _ _ (fun _ _ => List.length_range)
    rw [length]
    by_cases any : ∃k,k∈fibers j
    · obtain ⟨k,hk⟩ := any
      apply charge f inc valid j T _ (pick_nodup _ nd) _ (width_for k j (hits j k hk)).1
      intro a ha
      obtain ⟨_,_,lo,hi⟩ := hits j a ha
      exact ⟨lo,by omega⟩
    · have none : fibers j=[] := by
        cases eq : fibers j with
        | nil => rfl
        | cons k ys => exact False.elim (any ⟨k,eq ▸ List.mem_cons_self⟩)
      rw [none]; simp [WideDyadicHarmonic.measure]
  have comparison (zs : List Nat) : measure zs (fun j => (rows j).length)≤
      measure zs (fun j => (486*T*gap f j)/(rank j)^3) := by
    induction zs with
    | nil => exact Nat.le_refl _
    | cons j zs ih => exact Nat.add_le_add (pointwise j) ih
  have dstLen : dst.length≤measure js (fun j => (486*T*gap f j)/(rank j)^3) := by
    rw [family_measure]; exact comparison js
  rw [srcLen] at inject
  exact Nat.le_trans inject dstLen

end Erdos41.CubicGapPartition
#print axioms Erdos41.CubicGapPartition.transfer
