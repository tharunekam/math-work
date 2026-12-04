import W19JoinedOwners
import W19OddFlatTail
import Mathlib.Data.List.OfFn

/-!
A unit-height local tail S^s T F^f joined at the last double mark of a
previous owner certificate. The initial mark used to certify the tail is
identified with the actual preceding leaf, not emitted as a new cut.
-/

namespace W19LateQuotaTailGeometry

open W19ClockTraps W19EventModel W19GapTree W19NestFirstClocks W19NestFirstGeometry
  W19NestFirstTrace W19NestFirstLayouts W19JoinedOwners

def ones (n : ℕ) : Fin n → ℕ := fun _ => 1

theorem join_ones (m n : ℕ) : joinGaps (ones m) (ones n) = ones (m+n) := by
  funext i
  exact Fin.addCases (fun a => by simp only [joinGaps,Fin.addCases_left,ones])
    (fun a => by simp only [joinGaps,Fin.addCases_right,ones]) i

theorem whole_ones (n : ℕ) : wholeMax (ones (n+1))=1 := by
  apply W19OddFlatTail.closes_flat_span
  · intros; exact le_rfl
  · exact ⟨0, le_rfl, Nat.zero_lt_succ _, rfl⟩

private theorem onegap {n : ℕ} (i : Fin (n+1)) :
    Fin.cases 0 (ones n) i = if i.val=0 then 0 else 1 := by
  exact Fin.cases rfl (fun j => by simp [ones]) i

def unitLayout (o : Owner) (s f : ℕ) :=
  localEvent o true (s+1) f (ones ((s+1)+f))

theorem unit_layout (o : Owner) (s f : ℕ) :
    List.ofFn (unitLayout o s f) =
      ev o true true 0 :: (List.replicate s (ev o false true 1) ++ [ev o true true 1] ++
        List.replicate f (ev o true false 1)) := by
  let L := unitLayout o s f
  have h0 : before L 0=ev o true true 0 := rfl
  have hi (i : Fin s) : before L i.succ=ev o false true 1 := by
    have hu : i.val+1 < s+1 := by have := i.isLt; omega
    have hd : ¬ s+1 ≤ i.val+1 := Nat.not_le.mpr hu
    simp [L,unitLayout,before,localEvent,ev,onegap,hd,hu.le]
  have hm : middle L=ev o true true 1 := by
    simp [L,unitLayout,middle,localEvent,ev,onegap]
  have ht (i : Fin f) : after L i=ev o true false 1 := by
    have hu : s+1 ≤ (s+1)+(i.val+1) := by omega
    have hd : ¬ (s+1)+(i.val+1) ≤ s+1 := by omega
    simp [L,unitLayout,after,localEvent,ev,onegap,hu,hd]
  rw [ofFn_initial L,h0,hm,show (fun i : Fin s => before L i.succ)=(fun _ => ev o false true 1)
    from funext hi, show after L=(fun _ => ev o true false 1) from funext ht,
    List.ofFn_const,List.ofFn_const]

def virtual (o : Owner) (w : List Event) := ev o true true 0 :: w

theorem virtual_trace (o : Owner) (w : List Event) :
    ownerTrace o (virtual o w)=ev o true true 0 :: ownerTrace o w := by
  simp [virtual,ownerTrace,ev]

def tailCert {K : ℕ} (o : Owner) (w : List Event) (s f : ℕ) (hK : 1≤K)
    (ht : ownerTrace o w=List.replicate s (ev o false true 1) ++ [ev o true true 1] ++
      List.replicate f (ev o true false 1)) :
    OwnerCertificate K o (virtual o w) (f+1) (s+1) (ones (f+1)) (ones (s+1)) := by
  apply hostOwner o _ (ones (s+1)) (ones (f+1)) _ (fun _ => ⟨le_rfl,hK⟩)
    (fun _ => ⟨le_rfl,hK⟩) (whole_ones s).symm
  change ownerTrace o (virtual o w)=List.ofFn (localEvent o true (s+1) f (joinGaps (ones (s+1)) (ones f)))
  rw [join_ones,virtual_trace,ht]
  exact (unit_layout o s f).symm

def extend {K k l : ℕ} {o : Owner} {u v : List Event} {x : Fin k → ℕ} {y : Fin l → ℕ}
    (c : OwnerCertificate K o u k l x y) (hl : (traceAt c.first c.rest (Fin.last c.rest.length)).move=⟨o,true,true⟩)
    (s f : ℕ) (hK : 1≤K) (ht : ownerTrace o v=List.replicate s (ev o false true 1) ++
      [ev o true true 1] ++ List.replicate f (ev o true false 1)) :
    OwnerCertificate K o (u++v) (k+(f+1)) (l+(s+1)) (joinGaps x (ones (f+1)))
      (joinGaps y (ones (s+1))) := by
  let d := tailCert o v s f hK ht
  have hd : ev o true true 0 :: ownerTrace o v=d.first::d.rest :=
    (virtual_trace o v).symm.trans d.trace_eq
  obtain ⟨hf,hr⟩ := List.cons.inj hd
  apply joinOwner c d _ hl (hf ▸ rfl)
  change List.filter _ (u++v) = _
  rw [List.filter_append]
  change ownerTrace o u ++ ownerTrace o v = _
  rw [c.trace_eq,hr,List.cons_append]

end W19LateQuotaTailGeometry
