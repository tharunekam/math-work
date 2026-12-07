prelude
import PhaseHalving

namespace Rule30AlignedLagHalving
open Rule30WrapPhase (weight total)

private theorem combined (f g : Nat→Nat) (n : Nat) :
    total (fun i=>f i+g i) n=total f n+total g n := by
  induction n with | zero=>rfl | succ n ih=>simp only [total,ih];omega

private theorem mono (f g : Nat→Nat) (n : Nat) (h : ∀i,i<n→f i≤g i) : total f n≤total g n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>rw [total,total];exact Nat.add_le_add (ih fun i hi=>h i (by omega)) (h n (by omega))

private theorem turn (f : Nat→Nat) (n s : Nat) :
    total (fun i=>f (s+i)) n+f (s+n)=f s+total (fun i=>f (s+1+i)) n := by
  induction n with
  | zero=>simp [total]
  | succ n ih=>
    simp only [total]
    rw [show s+(n+1)=s+1+n by omega]
    omega

theorem rotate (f : Nat→Nat) (n : Nat) (period : ∀i,f (i+n)=f i) (s : Nat) :
    total (fun i=>f (s+i)) n=total f n := by
  induction s with
  | zero=>simp only [Nat.zero_add]
  | succ s ih=>have h:=turn f n s;rw [period] at h;omega

private theorem one_bit (a b c : Bool) (l : a=true→c=true) (r : b=true→c=true) :
    weight a+weight b≤weight c+weight (a&&b) := by
  cases a <;> cases b <;> cases c <;> simp_all [weight]

/-- One shift preserving the coarser gate controls the count in an entire fine period.
The overlap error is exact; a forbidden shift halves the old density. -/
theorem overlap (co fine : Nat→Bool) (p d : Nat) (period : ∀i,fine (i+p)=fine i)
    (old : ∀i,co (i+d)=co i) (sub : ∀i,fine i=true→co i=true) :
    2*total (fun i=>weight (fine i)) p≤total (fun i=>weight (co i)) p+
      total (fun i=>weight (fine i && fine (i+d))) p := by
  have points (i : Nat) : weight (fine i)+weight (fine (i+d))≤weight (co i)+weight (fine i&&fine (i+d)) :=
    one_bit _ _ _ (sub i) (fun h=>(old i) ▸ sub (i+d) h)
  have lim:=mono _ _ p (fun i _=>points i)
  rw [combined,combined] at lim
  have rot:=rotate (fun i=>weight (fine i)) p (fun i=>congrArg weight (period i)) d
  simp only [Nat.add_comm d] at rot
  rw [rot] at lim
  omega

private theorem blocks (f : Nat→Nat) (p : Nat) (period : ∀i,f (i+p)=f i) (b : Nat) :
    total f (b*p)=b*total f p := by
  have split (a n : Nat) : total f (a+n)=total f a+total (fun i=>f (a+i)) n := by
    induction n with | zero=>simp [total] | succ n ih=>rw [Nat.add_succ,total,total,ih];omega
  induction b with
  | zero=>simp [Nat.zero_mul,total]
  | succ b ih=>rw [Nat.succ_mul,Nat.succ_mul,split,ih,rotate f p period]

private theorem zero_count (n : Nat) : total (fun _=>0) n=0 := by
  induction n with | zero=>rfl | succ n ih=>simp only [total,ih]

theorem half (co fine : Nat→Bool) (p b d : Nat) (period : ∀i,fine (i+b*p)=fine i)
    (basic : ∀i,co (i+p)=co i) (old : ∀i,co (i+d)=co i) (sub : ∀i,fine i=true→co i=true)
    (excludes : ∀i,fine i=true→fine (i+d)=false) :
    2*total (fun i=>weight (fine i)) (b*p)≤b*total (fun i=>weight (co i)) p := by
  have both (i : Nat) : weight (fine i&&fine (i+d))=0:=by
    cases h:fine i
    · rfl
    · rw [excludes i h];rfl
  have h:=overlap co fine (b*p) d period old sub
  rw [show (fun i=>weight (fine i&&fine (i+d)))=(fun _=>0) by funext i;exact both i,
     zero_count,Nat.add_zero,blocks (fun i=>weight (co i)) p (fun i=>congrArg weight (basic i)) b] at h
  exact h

end Rule30AlignedLagHalving
#print axioms Rule30AlignedLagHalving.rotate
#print axioms Rule30AlignedLagHalving.overlap
#print axioms Rule30AlignedLagHalving.half
