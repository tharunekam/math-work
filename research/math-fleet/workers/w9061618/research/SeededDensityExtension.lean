prelude
import SparseSidonCriterion
import BlockGluing
import CubicCounting

namespace DenseSidon.Seeded
open DenseSidon.Greedy DenseSidon.Sparse DenseSidon.Blocks

/-- All requested integer density exponents hold eventually on the same set. -/
def Realizes (Q : Nat → Prop) (K : Nat → Prop) : Prop :=
  (∀ B, ∃ x, B<x ∧ Q x) ∧ Sidon Q ∧
    ∀ k, K k → ∃ C T : Nat, ∀ N, T≤N → N^(k-2)≤C^(2*k)*(count Q N)^(2*k)

private def seeded (P Q : Nat → Prop) (q : Nat) :=
  attach P (fun x => 0<x ∧ Q x) q

private theorem mem_points {Q : Nat → Prop} {N x : Nat} :
    x ∈ points Q N ↔ x≤N ∧ 0<x ∧ Q x := by
  simp [points,Nat.lt_succ_iff]

/-- Each positive tail element up to floor(N/q) gives a distinct point up to N. -/
theorem scaled_count (P Q : Nat → Prop) {q N : Nat} (hq : 0<q) :
    count Q (N/q) ≤ count (seeded P Q q) N := by
  let xs := points Q (N/q)
  have unique : xs.Nodup := List.nodup_range.filter _
  have mapped : (xs.map (fun x => q*x)).Nodup := List.pairwise_map.mpr
    (unique.imp (fun h e => h (Nat.eq_of_mul_eq_mul_left hq e)))
  have divle : q*(N/q)≤N := by have h := Nat.mod_add_div N q; omega
  have cover : xs.map (fun x => q*x) ⊆ points (seeded P Q q) N := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨le,pos,mem⟩ := mem_points.mp hx
    exact mem_points.mpr ⟨Nat.le_trans (Nat.mul_le_mul_left q le) divle,
      Nat.mul_pos hq pos, Or.inr ⟨x,⟨pos,mem⟩,rfl⟩⟩
  simpa only [count,List.length_map,xs] using mapped.length_le_of_subset cover

private theorem transfer_degree (P Q : Nat → Prop) {q k C T : Nat} (hq : 0<q)
    (old : ∀ m, T≤m → m^(k-2)≤C^(2*k)*(count Q m)^(2*k)) :
    ∀ N, (T+1)*q≤N → N^(k-2)≤(2*q*C)^(2*k)*(count (seeded P Q q) N)^(2*k) := by
  intro N enough
  let m := N/q
  have hm : T+1≤m := (Nat.le_div_iff_mul_le hq).2 enough
  have qle := Nat.mul_le_mul_left q (show 1≤m by omega)
  rw [Nat.mul_one] at qle
  have cut : N≤(2*q)*m := by
    have rem := Nat.mod_lt N hq
    have split : N%q+q*m=N := Nat.mod_add_div N q
    rw [Nat.mul_assoc]
    omega
  have source := old m (by omega)
  have counts : count Q m ≤ count (seeded P Q q) N := scaled_count P Q hq
  calc
    N^(k-2) ≤ ((2*q)*m)^(k-2) := Nat.pow_le_pow_left cut _
    _ = (2*q)^(k-2)*m^(k-2) := Nat.mul_pow _ _ _
    _ ≤ (2*q)^(2*k) * (C^(2*k)*(count Q m)^(2*k)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0<2*q) (by omega)) source
    _ ≤ (2*q*C)^(2*k)*(count (seeded P Q q) N)^(2*k) := by
      rw [Nat.mul_pow (2*q) C,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left counts _))

/-- Any realizable family of degrees remains realizable with every bit up to
the prescribed cutoff fixed in advance, provided the positive seed is Sidon. -/
theorem seeded_density_iff (P K : Nat → Prop) (B : Nat)
    (small : ∀ x, P x → 0<x ∧ x≤B) (hs : Sidon P) :
    (∃ Q, Realizes Q K) ↔ ∃ A, (∀ x, x≤B → (A x ↔ P x)) ∧ Realizes A K := by
  constructor
  · rintro ⟨Q,unbounded,qs,bounds⟩
    let q := 2*B+1
    have positive : 0<q := by dsimp [q]; omega
    have high : 2*B<q := by dsimp [q]; omega
    refine ⟨seeded P Q q,?_,?_,?_,?_⟩
    · intro x cap
      constructor
      · rintro (old | ⟨u,hu,rfl⟩)
        · exact old
        · have cut := Nat.mul_le_mul_left q (show 1≤u from hu.1)
          rw [Nat.mul_one] at cut
          omega
      · exact Or.inl
    · intro bound
      obtain ⟨x,hx,mem⟩ := unbounded bound
      have grow := Nat.mul_le_mul_right x (show 1≤q by omega)
      rw [Nat.one_mul] at grow
      exact ⟨q*x,by omega,Or.inr ⟨x,⟨by omega,mem⟩,rfl⟩⟩
    · exact sidon_attach (P:=P) (Q:=fun x => 0<x ∧ Q x) (M:=B) (q:=q) hs (fun a b c d ha hb hc hd => qs a b c d ha.2 hb.2 hc.2 hd.2)
        small (fun _ hu => hu.1) high
    · intro k hk
      obtain ⟨C,T,old⟩ := bounds k hk
      exact ⟨2*q*C,(T+1)*q,transfer_degree P Q positive old⟩
  · rintro ⟨A,_,realized⟩
    exact ⟨A,realized⟩

/-- The full integer Erdős 39 criterion is invariant under prescribing any
finite Sidon initial segment. -/
theorem global_iff_prescribed (P : Nat → Prop) (B : Nat)
    (small : ∀ x, P x → 0<x ∧ x≤B) (hs : Sidon P) :
    Global ↔ ∃ A, (∀ x, x≤B → (A x ↔ P x)) ∧ Realizes A (fun k => 2<k) :=
  seeded_density_iff P _ B small hs

/-- Unconditionally, every finite positive Sidon seed extends to an infinite
Sidon set with the full all-cutoff greedy density estimates up to degree six. -/
theorem prescribed_through_six (P : Nat → Prop) (B : Nat)
    (small : ∀ x, P x → 0<x ∧ x≤B) (hs : Sidon P) :
    ∃ A, (∀ x, x≤B → (A x ↔ P x)) ∧ Realizes A (fun k => 2<k ∧ k≤6) := by
  apply (seeded_density_iff P _ B small hs).mp
  refine ⟨union,union_unbounded,union_sidon,?_⟩
  intro k hk
  refine ⟨1,1,?_⟩
  intro N pos
  have cover : members N ⊆ points union N := by
    intro x hx
    obtain ⟨le,mem⟩ := member_iff.mp hx
    obtain ⟨n,hn⟩ := mem
    exact mem_points.mpr ⟨le,(occurs_below hn).1,⟨n,hn⟩⟩
  have cnt : (members N).length≤count union N := (members_nodup N).length_le_of_subset cover
  simpa only [Nat.one_pow,Nat.one_mul] using
    Nat.le_trans (cubic_exponents k N hk.1 hk.2 pos) (Nat.pow_le_pow_left cnt _)

end DenseSidon.Seeded
#print axioms DenseSidon.Seeded.scaled_count
#print axioms DenseSidon.Seeded.seeded_density_iff
#print axioms DenseSidon.Seeded.global_iff_prescribed
#print axioms DenseSidon.Seeded.prescribed_through_six
