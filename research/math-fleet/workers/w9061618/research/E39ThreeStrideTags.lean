import E39ThreeHeightColors

namespace DenseSidon.MixedRadix.IndexTwelveTags

/-- Three arithmetic progressions with pairwise uniquely decodable mixed sums. -/
def stride (M i : ℕ) : ℕ := if i=0 then 1 else if i=1 then M else M+1
def shortTag (M i p : ℕ) : ℕ := stride M i*(p%M)
def shortRadix (M : ℕ) : ℕ := 2*((M+1)*(M-1))+1
def shortWord (M i p w : ℕ) : ℕ := shortRadix M*w+shortTag M i p

theorem short_radix_exact {M : ℕ} (hm : 0<M) : shortRadix M+1=2*(M*M) := by
  cases M with
  | zero => omega
  | succ n =>
    simp only [shortRadix,Nat.succ_eq_add_one,Nat.add_sub_cancel]
    ring

private theorem tag_top {M i p : ℕ} (hm : 0<M) : shortTag M i p≤(M+1)*(M-1) := by
  have lo := Nat.mod_lt p hm
  have hi : stride M i≤M+1 := by unfold stride; split_ifs <;> omega
  exact Nat.mul_le_mul hi (by omega)

private theorem base_decode {k x y z t : ℕ} (hk : 0<k) (hx : x<k) (hz : z<k)
    (e : x+k*y=z+k*t) : x=z ∧ y=t := by
  have rem := congrArg (fun u => u%k) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hz] at rem
  have eq : k*y=k*t := by omega
  exact ⟨rem,Nat.eq_of_mul_eq_mul_left hk eq⟩

private theorem increasing_strides {M i j x y z t : ℕ} (hm : 0<M) (ij : i<j) (hi : j<3)
    (hx : x<M) (hy : y<M) (hz : z<M) (ht : t<M)
    (eq : stride M i*x+stride M j*y=stride M i*z+stride M j*t) : x=z ∧ y=t := by
  have cs : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by omega
  rcases cs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change 1*x+M*y=1*z+M*t at eq
    simp only [Nat.one_mul] at eq
    exact base_decode hm hx hz eq
  · change 1*x+(M+1)*y=1*z+(M+1)*t at eq
    simp only [Nat.one_mul] at eq
    exact base_decode (by omega : 0<M+1) (by omega : x<M+1) (by omega : z<M+1) eq
  · change M*x+(M+1)*y=M*z+(M+1)*t at eq
    have form (a b : ℕ) : M*a+(M+1)*b=b+M*(a+b) := by ring
    rw [form x y,form z t] at eq
    obtain ⟨yt,total⟩ := base_decode hm hy ht eq
    exact ⟨by omega,yt⟩

/-- Slopes 1, M and M+1 work over the integers at every positive modulus,
including even composite moduli. All three pairs are uniquely decodable. -/
theorem short_tag_decode {M i j a b c d : ℕ} (hm : 0<M) (hi : i<3) (hj : j<3) (ne : i≠j)
    (eq : shortTag M i a+shortTag M j b=shortTag M i c+shortTag M j d) :
    a%M=c%M ∧ b%M=d%M := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact increasing_strides hm lt hj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
      (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) eq
  · have rev : stride M j*(b%M)+stride M i*(a%M)=stride M j*(d%M)+stride M i*(c%M) := by
      simpa only [shortTag,Nat.add_comm] using eq
    obtain ⟨bd,ac⟩ := increasing_strides hm gt hi (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
      (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) rev
    exact ⟨ac,bd⟩

/-- All hard rows enforce both residues with exact common radix 2*M²−1.
Every original label is encoded and the old word sum is recoverable. -/
theorem short_hard_collision {M X Y a b c d wa wb wc wd : ℕ} (hm : 0<M) (hard : HardRow X Y)
    (eq : shortWord M (threeColor X) a wa+shortWord M (threeColor Y) b wb=
      shortWord M (threeColor X) c wc+shortWord M (threeColor Y) d wd) :
    wa+wb=wc+wd ∧ a%M=c%M ∧ b%M=d%M := by
  let i := threeColor X
  let j := threeColor Y
  have normal (p q u v : ℕ) : shortWord M i p u+shortWord M j q v=
      (shortTag M i p+shortTag M j q)+shortRadix M*(u+v) := by unfold shortWord; ring
  change shortWord M i a wa+shortWord M j b wb=shortWord M i c wc+shortWord M j d wd at eq
  rw [normal a b wa wb,normal c d wc wd] at eq
  have ab : shortTag M i a+shortTag M j b<shortRadix M := by
    have x := tag_top (i:=i) (p:=a) hm
    have y := tag_top (i:=j) (p:=b) hm
    unfold shortRadix
    omega
  have cd : shortTag M i c+shortTag M j d<shortRadix M := by
    have x := tag_top (i:=i) (p:=c) hm
    have y := tag_top (i:=j) (p:=d) hm
    unfold shortRadix
    omega
  obtain ⟨tags,words⟩ := base_decode (by unfold shortRadix; omega) ab cd eq
  exact ⟨words,short_tag_decode hm (Nat.mod_lt _ (by decide : 0<3)) (Nat.mod_lt _ (by decide : 0<3))
    (three_separate hard) tags⟩

/-- For a single nonnegative integer tag whose mixed sums determine both
residues, every range of allowed pair sums has at least M² different values. -/
theorem mixed_range_lower {M R : ℕ} (encode : Fin M × Fin M → Fin R)
    (decodes : Function.Injective encode) : M*M≤R := by
  simpa using Fintype.card_le_of_injective encode decodes

end DenseSidon.MixedRadix.IndexTwelveTags
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.short_radix_exact
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.short_tag_decode
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.short_hard_collision
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.mixed_range_lower
