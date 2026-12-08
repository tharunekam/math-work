import Mathlib.NumberTheory.LucasPrimality
import Repeated41TailPratt

namespace Repeated41TailPrattRegistered
open Repeated41TailRows Repeated41TailPratt

private theorem factors_complete {p : Nat} (hp : p.Prime) (fs : List (Nat × Nat))
    (hf : ∀ f∈fs, f.1.Prime) (hd : p ∣ factorProduct fs) : ∃ f ∈ fs, f.1=p := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa [factorProduct] using hd)).elim
  | cons f fs ih =>
    change p ∣ f.1^f.2*factorProduct fs at hd
    rcases hp.dvd_mul.mp hd with hh|ht
    · exact ⟨f,by simp,(Nat.prime_eq_prime_of_dvd_pow hp (hf f (by simp)) hh).symm⟩
    · obtain ⟨g,hg,hp'⟩ := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) ht
      exact ⟨g,List.mem_cons_of_mem _ hg,hp'⟩

private theorem one_iff {p a e : Nat} (hp : 2≤p) :
    (a : ZMod p)^e=1 ↔ a^e%p=1 := by
  have h := ZMod.natCast_eq_natCast_iff' (a^e) 1 p
  simpa only [Nat.cast_pow,Nat.cast_one,Nat.mod_eq_of_lt (show 1<p by omega)] using h

/-- The arithmetic certificate checker is sound by Mathlib's Lucas test. -/
theorem stock_lucas : Lucas := by
  intro p a fs hp he ha hf
  apply Nat.prime_def.mp
  apply lucas_primality p (a : ZMod p) ((one_iff hp).mpr ha)
  intro q hq hd
  rw [←he] at hd
  obtain ⟨f,hf',rfl⟩ := factors_complete hq fs (fun f hm => Nat.prime_def.mpr (hf f hm).1) hd
  exact fun hh => (hf f hf').2 ((one_iff hp).mp hh)

end Repeated41TailPrattRegistered
