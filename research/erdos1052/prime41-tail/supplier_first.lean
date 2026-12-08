import supplier_support
import supplier_obstructions

namespace SupplierFirst

private def divisor (k : Nat) : Nat := #[0, 0, 0, 0, 3, 0, 0, 2, 7, 0, 0, 2, 0, 2, 13, 0, 3, 2, 0, 2, 0, 0, 3, 2, 0, 0, 5, 0, 3, 2, 0, 2][k]?.getD 0

private theorem table : ∀ k : Fin 32,
    let p := 8191*k.val-1
    p≤18128 ∨ 3∣p+1 ∨ 5∣p+1 ∨
      (1<divisor k.val ∧ divisor k.val<p ∧ p%divisor k.val=0) := by decide +kernel

/-- This lowest possible supplier needs only two known saturated divisors. -/
theorem lower_bound {p : Nat} (large : 18128<p) (prime : SupplierSupport.Prime p)
    (hd : 8191∣p+1) (no3 : ¬3∣p+1) (no5 : ¬5∣p+1) : 262111≤p := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨k,h⟩ := hd
  have index : k<32 := by omega
  have val : 8191*k-1=p := by omega
  have result := table ⟨k,index⟩
  change (8191*k-1≤18128 ∨ 3∣8191*k-1+1 ∨ 5∣8191*k-1+1 ∨
    (1<divisor k ∧ divisor k<8191*k-1 ∧ (8191*k-1)%divisor k=0)) at result
  rw [val] at result
  rcases result with h|h|h|⟨h1,h2,h3⟩
  · omega
  · exact no3 h
  · exact no5 h
  · exact prime.2 _ h1 h2 h3

/-- Actual existence and sharp lower bound, in the cleared ordinary-product
balance. The three support facts apply precisely to the possible suppliers. -/
theorem exists_above (ps : List Nat) (present : 8191∈ps)
    (prime8191 : ∀ u v : Nat, 8191∣u*v → 8191∣u ∨ 8191∣v) {a e K : Nat}
    (ha : a%4=2) (ha3 : ¬3∣a) (he : 8∣e)
    (bal : (2^a+1)*(41^e+1)*(ps.map (fun p => p+1)).prod = K*ps.prod)
    (support : ∀ p∈ps, 8191∣p+1 →
      18128<p ∧ SupplierSupport.Prime p ∧ ¬3∣p+1 ∧ ¬5∣p+1) :
    ∃ p∈ps, 262111≤p ∧ 8191∣p+1 := by
  let t : SupplierObstructions.Sample := ⟨8191,13,1365⟩
  have ht : t ∈ SupplierObstructions.rows := by
    change (⟨8191,13,1365⟩ : SupplierObstructions.Sample) ∈ _ :: _
    exact List.Mem.head _
  obtain ⟨p,hp,hd⟩ := SupplierObstructions.exists_ordinary_supplier t ht ps present prime8191 ha ha3 he bal
  obtain ⟨big,hprime,h3,h5⟩ := support p hp hd
  exact ⟨p,hp,lower_bound big hprime hd h3 h5,hd⟩

end SupplierFirst
