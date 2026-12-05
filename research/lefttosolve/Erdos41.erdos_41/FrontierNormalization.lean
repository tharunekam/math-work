module
prelude
public import FrontierDecision
public import FrontierPositions

@[expose] public section
namespace Erdos41.FrontierNormalization

private theorem sum_offset (s : Nat) (l : List Nat) :
    (l.map (· + s)).sum = l.sum + l.length*s := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul]; omega

/-- Subtracting a common offset from any supported portion preserves uniqueness. -/
theorem pullback_add (s : Nat) {P : Nat → Prop} (hb : PrefixTransplant.B3 P) :
    PrefixTransplant.B3 (fun z => P (z+s)) := by
  intro l r hl hr ll lr he
  have sup (v : List Nat) (hv : PrefixTransplant.Supported (fun z => P (z+s)) v) :
      PrefixTransplant.Supported P (v.map (·+s)) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact hv z hz
  have perm := hb _ _ (sup l hl) (sup r hr) (by simpa using ll) (by simpa using lr)
    (by simp only [sum_offset,ll,lr,he])
  simpa [List.map_map,Function.comp_def] using perm.map (·-s)

private theorem down (r : List Nat) (s : Nat) (min : ∀a∈r, s≤a)
    (hb : PrefixTransplant.B3 (fun z => z∈r)) :
    PrefixTransplant.B3 (fun z => z∈r.map (·-s)) := by
  have sub {a : Nat} (h : a∈r.map (·-s)) : a+s∈r := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    simpa [Nat.sub_add_cancel (min x hx)] using hx
  intro l v hl hv
  exact pullback_add s hb l v (fun z hz => sub (hl z hz)) (fun z hz => sub (hv z hz))

private theorem sub_follows (d : Nat → Nat) (s : Nat) (k : Nat) (r xs : List Nat)
    (pr : ∀a∈r, s≤a) (px : ∀a∈xs, s≤a) (h : RootedFrontier.Follows d k r xs) :
    RootedFrontier.Follows d k (r.map (·-s)) (xs.map (·-s)) := by
  induction xs generalizing k r with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨above,cap,tail⟩ := h
    have sx := px x (by simp)
    refine ⟨?_,Nat.le_trans (Nat.sub_le _ _) cap,?_⟩
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      have hp0 := pr p hp
      have hp1 := above p hp
      change p-s < x-s
      omega
    · apply ih (k+1) (x::r) _ (fun a ha => px a (by simp [ha])) tail
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact sx
      · exact pr a ha

private theorem singleton (s : Nat) : PrefixTransplant.B3 (fun z => z∈[s]) := by
  intro l r hl hr hls hrs _
  have a : l=List.replicate 3 s := List.eq_replicate_iff.mpr ⟨hls,fun z hz => by simpa using hl z hz⟩
  have b : r=List.replicate 3 s := List.eq_replicate_iff.mpr ⟨hrs,fun z hz => by simpa using hr z hz⟩
  rw [a,b]

/-- At identical deadlines, forcing the first entry to zero preserves feasibility.
Thus the full first layer of the exact bitset decision may be replaced by a singleton seed. -/
theorem empty_iff_zero_seed (d : Nat → Nat) (n : Nat) :
    FrontierCandidates.empty d (n+1) 0 []=true ↔ FrontierCandidates.empty d n 1 [0]=true := by
  have eb : PrefixTransplant.B3 (fun z => z∈([] : List Nat)) := by
    intro l r hl hr
    exact singleton 0 l r (fun z hz => False.elim (by simpa using hl z hz))
      (fun z hz => False.elim (by simpa using hr z hz))
  rw [FrontierDecision.empty_iff d (n+1) 0 [] (by simp) eb,
    FrontierDecision.empty_iff d n 1 [0] (by simp) (singleton 0)]
  apply not_congr
  constructor
  · rintro ⟨l,hl,hf,hb⟩
    cases l with
    | nil => simp at hl
    | cons a xs =>
      obtain ⟨_,_,follows⟩ := hf
      have ord := (FrontierPositions.follows_iff d 1 [a] xs (by simp)).mp follows
      have low (x : Nat) (hx : x∈xs) : a≤x := by
        have ordered : (a::xs).Pairwise (· < ·) := by simpa using ord.1
        exact Nat.le_of_lt ((List.pairwise_cons.mp ordered).1 x hx)
      have sub := sub_follows d a 1 [a] xs (by simp) low follows
      have min (x : Nat) (hx : x∈xs.reverse++[a]) : a≤x := by
        simpa using (show x∈xs ∨ x=a from by simpa using hx).elim (low x) (fun e => e ▸ Nat.le_refl _)
      have old : PrefixTransplant.B3 (fun z => z∈xs.reverse++[a]) := by simpa using hb
      refine ⟨xs.map (·-a),by simpa using hl,by simpa using sub,?_⟩
      simpa [List.map_reverse] using down (xs.reverse++[a]) a min old
  · rintro ⟨xs,hl,hf,hb⟩
    exact ⟨0::xs,by simp [hl],⟨by simp, Nat.zero_le _,hf⟩,by simpa using hb⟩

end Erdos41.FrontierNormalization
#print axioms Erdos41.FrontierNormalization.pullback_add
#print axioms Erdos41.FrontierNormalization.empty_iff_zero_seed
