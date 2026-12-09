prelude
import PositivePhysicalPrograms
import PurePhysicalGeneration
import PhysicalTimeCosets

namespace Rule30PhysicalMask

open Rule30Idle (Bits)
open Rule30Control (legalPerm)
open Rule30PhysicalStrip (attainable attainedSigned legalMap)
open Rule30BinaryTower (FiniteMap Phase)

theorem positive_reaches_all (r m w : Nat) (clock : w≤2*2^r) (len : w≤2*(2^r*m)) :
    ∀ g : SignedMap w, signedLegal w g → attainedSigned w (2^r*m) g := by
  apply physical_signed_generates r m w clock len _ (Rule30PhysicalStrip.attained_signed_closed w _)
  · exact fun _ h => h.1
  · rintro g hg ⟨bit,p,q,hit⟩
    refine ⟨hg,1,?_,bit⟩
    rw [Nat.one_mul]
    exact ⟨p,q,fun x => (hit x).symm⟩

/-- Every physical map with permitted coefficients is attained at each
sufficiently late block count. The controls work simultaneously on all inputs. -/
theorem every_legal_eventually (r m w : Nat) (clock : w≤2*2^r) (len : w≤2*(2^r*m))
    (f : Bits w → Bits w) (hf : legalMap w f) :
    ∃ N, ∀ n, N≤n → attainable w (n*(2^r*m)) f := by
  obtain ⟨gs,hg,eq⟩ := hf
  let p := Rule30Control.wordPerm w gs hg
  have same : p.forward=f := funext fun x => (Rule30Control.wordPerm_apply w gs hg x).trans (eq x).symm
  have sat := positive_reaches_all r m w clock len
  obtain ⟨_,L,loop,phase⟩ := sat (1,⟨true⟩) (Rule30Control.legalPerm_closed w).unit
  have odd : L%2=1 := by
    change true=decide (L%2=1) at phase
    exact of_decide_eq_true phase.symm
  obtain ⟨_,n,real,_⟩ := sat (p,1) (Rule30Control.wordPerm_legal w gs hg)
  rw [same] at real
  exact ⟨n+(2^w-1)*(L-1),Rule30PhysicalStrip.all_late_block_lengths odd loop
    (Rule30PhysicalStrip.dyadic_physical_idle w (2^r*m)) real⟩

private noncomputable def tables {X Y : Type} (ys : List Y) (d : Y) : List X → List (X → Y)
  | [] => [fun _ => d]
  | x::xs => ys.flatMap (fun b => (tables ys d xs).map (fun h v =>
      @ite Y (v=x) (Classical.propDecidable _) b (h v)))

private theorem complete_tables {X Y : Type} (ys : List Y) (d : Y) (full : ∀ y, y∈ys) (f : X → Y) :
    ∀ xs, ∃ h, h∈tables ys d xs ∧ ∀ v, v∈xs → h v=f v
  | [] => ⟨fun _ => d,.head _,fun _ no => by cases no⟩
  | x::xs => by
    obtain ⟨h,hm,agree⟩ := complete_tables ys d full f xs
    let k := fun v => @ite Y (v=x) (Classical.propDecidable _) (f x) (h v)
    refine ⟨k,List.mem_flatMap.mpr ⟨f x,full _,List.mem_map.mpr ⟨h,hm,rfl⟩⟩,?_⟩
    intro v hv
    by_cases e : v=x
    · cases e; simp [k]
    · have tail : v∈xs := (List.mem_cons.mp hv).resolve_left e
      simp [k,e,agree _ tail]

private theorem uniform_list {X : Type} (P : X → Prop) (Q : Nat → X → Prop)
    (h : ∀ x, P x → ∃ n, ∀ t, n≤t → Q t x) :
    ∀ xs : List X, ∃ N, ∀ t, N≤t → ∀ x, x∈xs → P x → Q t x
  | [] => ⟨0,fun _ _ _ none => by cases none⟩
  | x::xs => by
    obtain ⟨K,tail⟩ := uniform_list P Q h xs
    by_cases px : P x
    · obtain ⟨L,head⟩ := h x px
      refine ⟨K+L,?_⟩
      intro t ht v hv pv
      cases hv with
      | head => exact head t (by omega)
      | tail _ rest => exact tail t (by omega) v rest pv
    · refine ⟨K,?_⟩
      intro t ht v hv pv
      cases hv with
      | head => exact False.elim (px pv)
      | tail _ rest => exact tail t ht v rest pv

private def blankState : (w : Nat) → Bits w
  | 0 => ()
  | n+1 => (blankState n,false)

theorem every_legal_eventually_uniform (r m w : Nat) (clock : w≤2*2^r) (len : w≤2*(2^r*m)) :
    ∃ N, ∀ t, N≤t → ∀ f : Bits w → Bits w, legalMap w f → attainable w (t*(2^r*m)) f := by
  let states := Rule30BinaryTower.allStates w
  let functions := tables states (blankState w) states
  obtain ⟨N,hn⟩ := uniform_list (legalMap w) (fun t f => attainable w (t*(2^r*m)) f)
    (every_legal_eventually r m w clock len) functions
  refine ⟨N,?_⟩
  intro t ht f hf
  obtain ⟨g,hm,eq⟩ := complete_tables states (blankState w) (Rule30BinaryTower.all_states_complete w) f states
  have same : g=f := funext fun x => eq x (Rule30BinaryTower.all_states_complete w x)
  rw [←same] at hf ⊢
  exact hn t ht g hm hf

/-- The exact late-time law for every residual phase. The time threshold is
uniform in the desired map, the residual step, and the initial strip state. -/
theorem controlled_strip_all_widths (r w : Nat) (clock : w≤2*2^r) (rwBound : r≤w) :
    ∃ N, ∀ n, N≤n → ∀ s, s<2^r → ∀ f : Bits w → Bits w,
      attainable w (2^r*n+s) f ↔ ∃ g, legalMap w g ∧ f=Rule30PhysicalStrip.quietMap w s ∘ g := by
  have len : w≤2*(2^r*1) := by simpa using clock
  obtain ⟨N,h⟩ := every_legal_eventually_uniform r 1 w clock len
  have mul : 2^r*2^(w-r)=2^w := by rw [←Nat.pow_add,show r+(w-r)=w by omega]
  have upper : 2^r≤2^w := Nat.pow_le_pow_right (by decide) rwBound
  refine ⟨N,?_⟩
  intro n hn s hs f
  apply Rule30PhysicalStrip.late_clock_coset r n w s (2^(w-r)) N clock mul (by omega) hn _ f
  intro t ht g hg
  have certified := h t ht g hg
  simpa only [Nat.mul_one,Nat.mul_comm t] using certified

#print axioms positive_reaches_all
#print axioms every_legal_eventually
#print axioms every_legal_eventually_uniform
#print axioms controlled_strip_all_widths

end Rule30PhysicalMask
