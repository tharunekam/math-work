module
prelude
public import ManyExceptionalGaps

@[expose] public section
namespace Erdos41.ManyGapRanks
open CrossingHorizon StretchFamilies StretchPartition ManyExceptionalGaps
open CubicDeletionBox (pick pick_mem)

def hits (test : Nat → Bool) : Nat → Nat → List Nat
  | _,0 => []
  | b,n+1 => if test b then b::hits test (b+1) n else hits test (b+1) n

theorem hits_mem (test : Nat → Bool) (n b j : Nat) :
    j∈hits test b n ↔ b≤j ∧ j<b+n ∧ test j=true := by
  induction n generalizing b with
  | zero => simp [hits]; intro low high; omega
  | succ n ih =>
    by_cases h : test b=true
    · rw [hits,if_pos h,List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨lo,hi,pos⟩)
        · exact ⟨Nat.le_refl _,by omega,h⟩
        · exact ⟨by omega,by omega,pos⟩
      · rintro ⟨lo,hi,pos⟩; by_cases eq : j=b
        · exact Or.inl eq
        · exact Or.inr ⟨by omega,by omega,pos⟩
    · rw [hits,if_neg h,ih]
      constructor
      · rintro ⟨lo,hi,pos⟩; exact ⟨by omega,by omega,pos⟩
      · rintro ⟨lo,hi,pos⟩
        have diff : j≠b := fun eq => h (eq ▸ pos)
        exact ⟨by omega,by omega,pos⟩

theorem hits_length (test : Nat → Bool) (n b : Nat) : (hits test b n).length=badCount test b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    by_cases h : test b=true
    · simp only [hits,badCount,if_pos h,List.length_cons,ih]; omega
    · simp only [hits,badCount,if_neg h,ih,Nat.zero_add]

theorem hits_nodup (test : Nat → Bool) (n b : Nat) : (hits test b n).Nodup := by
  induction n generalizing b with
  | zero => exact List.nodup_nil
  | succ n ih =>
    by_cases h : test b=true
    · rw [hits,if_pos h,List.nodup_cons]
      refine ⟨fun mem => ?_,ih _⟩
      have lo := ((hits_mem test n (b+1) b).mp mem).1
      omega
    · rw [hits,if_neg h]; exact ih _

def ranks (f : Nat → Nat) (K v : Nat) := hits (bad f K) (2^v) (2^v)
noncomputable def many (f : Nat → Nat) (K J p : Nat) :=
  pick (fun v => J≤v ∧ p<(ranks f K v).length) (List.range (2*J+1))

theorem rank_spec (f : Nat → Nat) (K v : Nat) :
    (ranks f K v).Nodup ∧ ∀j,j∈ranks f K v ↔ 2^v≤j ∧ j<2^(v+1) ∧
      K*(j+1)^2<f (j+1)-f j := by
  refine ⟨hits_nodup _ _ _,fun j => ?_⟩
  rw [ranks,hits_mem,Nat.pow_succ]
  simp only [bad,decide_eq_true_eq]
  omega

/-- Among all J+1 dyadic exponents from J to 2J, all but at most the
stated number exhibit more than p distinct large gaps in their own block. -/
theorem frequency (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K J p : Nat) :
    J+1≤262144*d*(K+1)*(p+1)+(many f K J p).length := by
  let E := exceptional f K J p
  let H := many f K J p
  have covered (t : Nat) (ht : t∈List.range (J+1)) : J+t∈E++H := by
    have top := List.mem_range.mp ht
    by_cases good : blockCount f K (J+t)≤p
    · exact List.mem_append.mpr (Or.inl (exceptional_mem.mpr ⟨by omega,by omega,good⟩))
    · apply List.mem_append.mpr; right; apply pick_mem.mpr
      refine ⟨List.mem_range.mpr (by omega),by omega,?_⟩
      change p<(hits (bad f K) (2^(J+t)) (2^(J+t))).length
      rw [hits_length]; change p<blockCount f K (J+t); omega
  have all := CubicDeletionCode.injection (List.range (J+1)) (E++H) (fun t => J+t)
    List.nodup_range covered (fun _ _ _ _ eq => by omega)
  rw [List.length_range,List.length_append] at all
  exact Nat.le_trans all (Nat.add_le_add_right (count f inc valid dp cap K J p) H.length)

end Erdos41.ManyGapRanks
#print axioms Erdos41.ManyGapRanks.rank_spec
#print axioms Erdos41.ManyGapRanks.frequency
