import Std

/-!
The area equation for a side-140 anchor has three natural solutions in the
prefix range 48 through 29,400. Each pair of bit masks records residues of
3(s² + 19600), then the corresponding residues of N. The kernel checks
both implications at every residue. The modulus 125 leaves nine offsets,
so the final computation checks only 236 blocks of nine candidates.
-/
namespace W101Side140Sieve

private def sideTerm (s : Nat) := 3*(s*s+19600)
private def cubic (n : Nat) := n*(n+1)*(n+2)

private theorem mulCongr {m a b c d : Nat} (ha : a%m=c%m) (hb : b%m=d%m) :
    (a*b)%m=(c*d)%m := by
  rw [Nat.mul_mod a b m, Nat.mul_mod c d m, ha, hb]

private theorem addCongr {m a b c d : Nat} (ha : a%m=c%m) (hb : b%m=d%m) :
    (a+b)%m=(c+d)%m := by
  rw [Nat.add_mod a b m, Nat.add_mod c d m, ha, hb]

private theorem side_mod (s m : Nat) : sideTerm s % m = sideTerm (s%m) % m := by
  have same := (Nat.mod_mod s m).symm
  exact mulCongr rfl (addCongr (mulCongr same same) rfl)

private theorem cubic_mod (n m : Nat) : cubic n % m = cubic (n%m) % m := by
  have same := (Nat.mod_mod n m).symm
  exact mulCongr (mulCongr same (addCongr same rfl)) (addCongr same rfl)

private structure Gate where
  modulus : Nat
  values : Nat
  prefixes : Nat
deriving DecidableEq

private def firstGate : Gate := ⟨125, 16465277086405687170006718078792380813, 31901471898837999839158708300251398145⟩

private def gates : List Gate :=
  [firstGate,
   ⟨128, 31948365550332435810597512425784215560, 1668026000017074362630987807079825416⟩,
   ⟨189, 374876597229194387124347312370728530787874816131136, 46010983745354905907963990899905328634103249692100399142⟩,
   ⟨187, 28388612833576429014125928920118990863729203431832437512, 33159304794154085642181413650180919653678705757882339464⟩,
   ⟨181, 107618743766936415393872741213263715130259598112357141, 2525330919975530971151321559799636376812122126863896789⟩,
   ⟨37, 64702336473, 110350339019⟩,
   ⟨23, 3535014, 224220⟩]

private def Sound (g : Gate) : Prop :=
  0 < g.modulus ∧
  (∀ i : Fin g.modulus, g.values.testBit (sideTerm i.val % g.modulus) = true) ∧
  (∀ i : Fin g.modulus, g.values.testBit (cubic i.val % g.modulus) = true →
      g.prefixes.testBit i.val = true)

private instance (g : Gate) : Decidable (Sound g) := by unfold Sound; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem masks_checked : ∀ g ∈ gates, Sound g := by decide

private def passes (n : Nat) : Bool :=
  gates.all (fun g => g.prefixes.testBit (n % g.modulus))

private theorem passes_of_equation {n s : Nat} (e : sideTerm s = cubic n) :
    passes n = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨hm, square, prefix_ok⟩ := masks_checked g hg
  have eqmod : cubic (n%g.modulus) % g.modulus = sideTerm (s%g.modulus) % g.modulus := by
    rw [← cubic_mod, ← side_mod, e]
  apply prefix_ok ⟨n%g.modulus, Nat.mod_lt _ hm⟩
  change g.values.testBit (cubic (n%g.modulus) % g.modulus) = true
  rw [eqmod]
  exact square ⟨s%g.modulus, Nat.mod_lt _ hm⟩

private def offsets : List Nat := [0,23,24,25,48,50,74,123,124]

set_option maxRecDepth 8192 in
private theorem offset_certificate : ∀ i : Fin 125,
    firstGate.prefixes.testBit i.val = true → i.val ∈ offsets := by decide

private theorem offset_of_passes {n : Nat} (h : passes n = true) : n%125 ∈ offsets := by
  apply offset_certificate ⟨n%125, Nat.mod_lt _ (by decide)⟩
  exact (List.all_eq_true.mp h) firstGate List.mem_cons_self

private def accepted (n : Nat) :=
  !passes n || decide (n<48 ∨ 29400<n ∨ n=48 ∨ n=624 ∨ n=29400)

private def block (q : Nat) := offsets.all (fun r => accepted (125*q+r))

private def blocks : Nat → Bool
  | 0 => true
  | q+1 => block q && blocks q

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem blocks_checked : blocks 236 = true := by decide

private theorem block_of_lt (k q : Nat) (h : blocks k = true) (lt : q < k) :
    block q = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    have both : block k = true ∧ blocks k = true := by simpa [blocks] using h
    by_cases he : q = k
    · simpa [he] using both.1
    · exact ih both.2 (by omega)

private theorem prefix_classification {N s : Nat} (lo : 48 ≤ N) (hi : N ≤ 29400)
    (e : sideTerm s = cubic N) : N=48 ∨ N=624 ∨ N=29400 := by
  have pass := passes_of_equation e
  have hq := block_of_lt 236 (N/125) blocks_checked (by omega)
  have ha := (List.all_eq_true.mp hq) (N%125) (offset_of_passes pass)
  rw [Nat.div_add_mod] at ha
  have alternatives : N<48 ∨ 29400<N ∨ N=48 ∨ N=624 ∨ N=29400 := by
    simpa [accepted, pass] using ha
  omega

private theorem equal_sides {a b : Nat} (h : a^2 = b^2) : a = b :=
  Nat.mul_self_inj.mp (by simpa [Nat.pow_two] using h)

/-- Complete natural side-length classification through the third solution. -/
theorem bounded_29400_iff (N s : Nat) (lo : 48 ≤ N) (hi : N ≤ 29400) :
    3*(s^2+19600)=N*(N+1)*(N+2) ↔
      (N=48 ∧ s=140) ∨ (N=624 ∧ s=9020) ∨ (N=29400 ∧ s=2910600) := by
  constructor
  · intro e
    have h : sideTerm s = cubic N := by simpa [sideTerm, cubic, Nat.pow_two] using e
    rcases prefix_classification lo hi h with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, equal_sides (by omega)⟩
    · exact Or.inr (Or.inl ⟨rfl, equal_sides (by omega)⟩)
    · exact Or.inr (Or.inr ⟨rfl, equal_sides (by omega)⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

#print axioms masks_checked
#print axioms blocks_checked
#print axioms bounded_29400_iff
end W101Side140Sieve
