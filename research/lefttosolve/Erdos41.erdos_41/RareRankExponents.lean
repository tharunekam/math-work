module
prelude
public import ManyExceptionalGaps

@[expose] public section
namespace Erdos41.RareRankExponents
open CubicDeletionBox (pick pick_mem pick_nodup)
open ManyExceptionalGaps CrossingHorizon

noncomputable def before (P : Nat → Prop) (N : Nat) := pick P (List.range N)
noncomputable def block (P : Nat → Prop) (J : Nat) := pick (fun v => J≤v ∧ P v) (List.range (2*J+1))
noncomputable def slice (P : Nat → Prop) (a n : Nat) := pick (fun v => a≤v ∧ P v) (List.range (a+n))

theorem exponent_prefix (P : Nat → Prop) {C : Nat} (cp : 0<C) (local_ : ∀J,(block P J).length≤C)
    (k : Nat) : (before P (2^k)).length≤C*(k+1) := by
  induction k with
  | zero =>
    have h := (pick_nodup P (List.nodup_range (n:=1))).length_le_of_subset
      (l₂:=List.range 1) (fun _ hv => (pick_mem.mp hv).1)
    simpa only [List.length_range,Nat.pow_zero,Nat.reduceAdd,Nat.mul_one,before] using (Nat.le_trans h cp)
  | succ k ih =>
    let M := 2^k
    let xs := before P (2^(k+1))
    let old := before P M
    let fresh := block P M
    have cover (v : Nat) (hv : v∈xs) : v∈old++fresh := by
      obtain ⟨bound,prop⟩ := pick_mem.mp hv
      have hi := List.mem_range.mp bound
      change v<2^(k+1) at hi
      rw [Nat.pow_succ] at hi
      change v<M*2 at hi
      apply List.mem_append.mpr
      by_cases early : v<M
      · exact Or.inl (pick_mem.mpr ⟨List.mem_range.mpr early,prop⟩)
      · exact Or.inr (pick_mem.mpr ⟨List.mem_range.mpr (by omega),by omega,prop⟩)
    have count := (show xs.Nodup from pick_nodup _ List.nodup_range).length_le_of_subset cover
    rw [List.length_append] at count
    have freshCap : fresh.length≤C := local_ M
    have oldCap : old.length≤C*(k+1) := ih
    rw [Nat.mul_succ C (k+1)]
    exact Nat.le_trans count (Nat.add_le_add oldCap freshCap)

/-- Uniform in the initial exponent. In any interval of at most 2^k
exponents the count of exceptional exponents is at most C(k+2). -/
theorem moving (P : Nat → Prop) {C : Nat} (cp : 0<C) (local_ : ∀J,(block P J).length≤C)
    (k a n : Nat) (bounded : n≤2^k) : (slice P a n).length≤C*(k+2) := by
  have nd : (slice P a n).Nodup := pick_nodup _ List.nodup_range
  by_cases late : n≤a
  · have cover : slice P a n⊆block P a := by
      intro v hv; obtain ⟨mem,lo,p⟩ := pick_mem.mp hv
      have top := List.mem_range.mp mem
      exact pick_mem.mpr ⟨List.mem_range.mpr (by omega),lo,p⟩
    exact Nat.le_trans (nd.length_le_of_subset cover)
      (Nat.le_trans (local_ a) (Nat.le_mul_of_pos_right _ (by omega)))
  · have cover : slice P a n⊆before P (2^(k+1)) := by
      intro v hv; obtain ⟨mem,_,p⟩ := pick_mem.mp hv
      have top := List.mem_range.mp mem
      apply pick_mem.mpr; refine ⟨List.mem_range.mpr ?_,p⟩
      rw [Nat.pow_succ]; omega
    exact Nat.le_trans (nd.length_le_of_subset cover) (exponent_prefix P cp local_ (k+1))

theorem aligned (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K p k a n : Nat) (bounded : n≤2^k) :
    (slice (fun v => blockCount f K v≤p) a n).length≤(262144*d*(K+1)*(p+1))*(k+2) :=
  moving _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) dp) (Nat.succ_pos _)) (Nat.succ_pos _))
    (fun J => count f inc valid dp cap K J p) k a n bounded

end Erdos41.RareRankExponents
#print axioms Erdos41.RareRankExponents.exponent_prefix
#print axioms Erdos41.RareRankExponents.moving
#print axioms Erdos41.RareRankExponents.aligned
