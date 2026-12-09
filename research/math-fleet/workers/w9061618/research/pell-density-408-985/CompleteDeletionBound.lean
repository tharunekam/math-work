prelude
import SurvivingWords
import DeletionSeparation
import DeletionTables

namespace DenseSidon.MixedRadix

def oneThrough (B : Nat) : List Nat := (List.range B).map (fun n => n+1)

theorem oneThrough_mem {p B : Nat} : p∈oneThrough B ↔ 0<p ∧ p≤B := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have small := List.mem_range.mp hi
    omega
  · rintro ⟨h,le⟩
    exact List.mem_map.mpr ⟨p-1,List.mem_range.mpr (by omega),by omega⟩

theorem oneThrough_length (B : Nat) : (oneThrough B).length=B := by simp [oneThrough]

def labelFloor (k : Nat) := 2^(408*((k-1)*(k-1))/985-1)

noncomputable def Coordinates.witnessTable (F : Coordinates) (k s : Nat) : List Int :=
  let lo := (moduli F.q 0 s).prod
  let hi := (moduli F.q s (k-s)).prod
  collisionList lo hi (labelCap k*labelCap s/lo) (labelCap k/hi) (oneThrough (labelCap s))

noncomputable def Coordinates.deletionTable (F : Coordinates) (P : Nat → Prop) (k s : Nat) : List Nat :=
  divisorOwners (fun a => P a ∧ F.height a=k) (labelFloor k) (F.witnessTable k s)

private theorem block_product {F : Coordinates} (grow : ∀ j,2^(2*j+1)<F.q j) {s k : Nat} (h : s≤k) :
    2^(k*k) ≤ (moduli F.q 0 s).prod * (moduli F.q s (k-s)).prod := by
  have l : 2^(s*s) ≤ (moduli F.q 0 s).prod := by simpa using (modulus_growth F.q grow 0 s).1
  have r := (modulus_growth F.q grow s (k-s)).1
  rw [show s+(k-s)=k by omega] at r
  have prod := Nat.mul_le_mul l r
  rw [←Nat.pow_add] at prod
  have sq := Nat.mul_le_mul h h
  rwa [show s*s+(k*k-s*s)=k*k by omega] at prod

/-- Total size of the actual list used to remove labels through height K. -/
theorem Coordinates.deletion_table_size (F : Coordinates) (P : Nat → Prop)
    (grow : ∀ j,2^(2*j+1)<F.q j) (K : Nat) :
    (allHeightOwners (F.deletionTable P) K).length ≤ (K+1)*(K+1)*2^(239*(K*K)/577+2) := by
  apply allHeightOwners_size
  intro k _ s sk ratio
  unfold Coordinates.deletionTable
  rw [divisorOwners_length]
  rw [Nat.add_comm (239*(k*k)/577) 2]
  exact collisionList_size _ (Nat.le_of_eq (oneThrough_length _)) (block_product grow sk) ratio
    (Nat.le_refl (labelCap k)) (Nat.le_refl (labelCap s))

/-- The table really covers every discarded label: both bounds concern the
same family, the same witness and the same two digit heights. -/
theorem Coordinates.discard_in_table (F : Coordinates) (P : Nat → Prop)
    (grow : ∀ j,2^(2*j+1)<F.q j) (cop : ∀ i j,j<i → Nat.Coprime (F.q i) (F.q j))
    (valid : ∀ p, P p → F.valid p) (positive : ∀ p, P p → 0<p ∧ 32≤F.height p)
    (cap : ∀ p, P p → p≤labelCap (F.height p)) (floor : ∀ p, P p → labelFloor (F.height p)≤p)
    (primes : ∀ p q,P p → P q → p≠q → Nat.Coprime p q)
    (factor : ∀ a b c d,P a → P b → P c → P d → a*b=c*d →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c))
    {a K : Nat} (pa : P a) (le : F.height a≤K) (bad : F.discard P a) :
    a∈allHeightOwners (F.deletionTable P) K := by
  let k := F.height a
  have pos (p : Nat) (hp : P p) : 0<p ∧ 0<F.height p :=
    ⟨(positive p hp).1,Nat.lt_of_lt_of_le (by decide : 0<32) (positive p hp).2⟩
  have contains (p : Nat) (hp : P p) : p∈oneThrough (labelCap (F.height p)) :=
    oneThrough_mem.mpr ⟨(pos p hp).1,cap p hp⟩
  obtain ⟨s,sk,ratio,w,mem,nz,div⟩ :=
    F.discard_has_witness P grow cop valid pos cap factor (fun j => oneThrough (labelCap j)) contains pa bad
  have small := collisionList_magnitude (fun d hd => (oneThrough_mem.mp hd).2) mem
  have sep := large_prime_square (positive a pa).2 ratio (Nat.le_refl (labelCap k)) (Nat.le_refl (labelCap s))
  have hit : a∈F.deletionTable P k s := divisorOwners_mem
    (fun p q (hp : P p ∧ F.height p=k) (hq : P q ∧ F.height q=k) neq => primes _ _ hp.1 hq.1 neq)
    ⟨pa,rfl⟩ (floor a pa) div mem nz (Nat.lt_of_le_of_lt small sep)
  exact allHeightOwners_mem le sk ratio hit

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.Coordinates.deletion_table_size
#print axioms DenseSidon.MixedRadix.Coordinates.discard_in_table
