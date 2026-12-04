/- SPDX-License-Identifier: Apache-2.0
An exclusive marked child in a live primary pair can carry the *entire*
winning residual of a different, currently active but unmarked owner
view. No bound on its future marked pattern or number of turns.
Primitive Keep/interleave and bind inductions follow accepted Erdős 591,
@aliuyar1234, upstream 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19MarkedCuts
import W19ScriptHeader
namespace W19DormantTransfer
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer W19ScriptHeader

def Win {E : Type} (f : ℕ → ℕ) (P : Option E → Prop) (t : LabelledGame (Option E)) (a : ℕ) : Prop :=
  ((increasing t a).score P).outcome f true

def Live {B E : Type} (f : ℕ → ℕ) (P : Option E → Prop) (v : View B E) (p : Script B) (a : ℕ) : Prop :=
  Win f P (v.game p) a

/-- Moving only a historical clock floor never changes which residual wins.
The Builder may always choose a sufficiently late element of its subsequence. -/
theorem changeFloor {E : Type} (f : ℕ → ℕ) (hf : StrictMono f) (P : Option E → Prop)
    (t : LabelledGame (Option E)) (a b : ℕ) (h : Win f P t a) : Win f P t b := by
  induction t generalizing a b with
  | terminal z => exact h
  | architect t ih =>
    obtain ⟨n,hn⟩ := h
    exact ⟨n,ih n a b hn⟩
  | builder t ih =>
    have fresh : ∀ᶠ i in atTop, max a b < f i :=
      (eventually_gt_atTop _).mono fun i hi => hi.trans_le (hf.id_le i)
    change ∀ᶠ i in atTop, ((if b < f i then increasing (t (f i)) (f i)
      else LabelledGame.terminal none).score P).outcome f true
    change ∀ᶠ i in atTop, ((if a < f i then increasing (t (f i)) (f i)
      else LabelledGame.terminal none).score P).outcome f true at h
    filter_upwards [h,fresh] with i hi ht
    simpa only [if_pos ((le_max_left a b).trans_lt ht),if_pos ((le_max_right a b).trans_lt ht)] using hi

/-- Before a cut-free child, an arbitrary live opponent residual yields a
unary winning condition on the returned physical value. No hypothetical
choice of a later child quota or a common last numerical stamp is used. -/
theorem plainPrefixForce {A B E : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option E → Prop) (v : View B E) (p : Script A) (plain : Plain p)
    (k : A → Script B) (a : ℕ) (h : Live f P v (p.bind k) a) :
    Force f (fun x => ∀ b, Live f P v (k x) b) p := by
  induction p generalizing a with
  | done x => exact fun b => changeFloor f hf P _ a b h
  | architect | cut => exact plain.elim
  | builder t ih =>
    have fresh : ∀ᶠ i in atTop, a < f i :=
      (eventually_gt_atTop _).mono fun i hi => hi.trans_le (hf.id_le i)
    change Win f P (v.game (.builder fun n => (t n).bind k)) a at h
    rw [v.builder] at h
    change ∀ᶠ i in atTop, ((if a < f i then increasing (v.game ((t (f i)).bind k)) (f i)
      else LabelledGame.terminal none).score P).outcome f true at h
    filter_upwards [h,fresh] with i hi hh
    exact ih (f i) (plain _) (f i) (by simpa only [Live,Win,if_pos hh] using hi)

/-- In particular v may be either actual AB/AC/BC pair view. The dormant
projection is unmarked, while the primary endpoint may be fully marked to
any finite depth, with unrestricted future Architect choices and cuts. -/
theorem defer_unmarked {B E : Type} (f : ℕ → ℕ) (hf : StrictMono f) (P : Option E → Prop)
    (v : View B E) (d : ℕ) (b : Bool) (k : Value d → Script B) (floor : ℕ)
    (live : Live f P v ((sub d false).bind k) floor) :
    Keep f (fun x => ∀ a, Live f P v (k x) a) (sub d b) :=
  subTransfer f d false b _ (plainPrefixForce f hf P v _ (W19MarkedCuts.subFalsePlain d) k floor live)

private def Keeps {A : Type} (f : ℕ → ℕ) (P : A → Prop) : LabelledGame A → Prop
  | .terminal x => P x
  | .architect t => ∀ n, Keeps f P (t n)
  | .builder t => ∀ᶠ k in atTop, Keeps f P (t (f k))

private theorem keepsFinish {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (p : Script A) (k : A → B) (bad : B) (hb : Q bad) (h : Keep f P p)
    (hk : ∀ x, P x → Q (k x)) : Keeps f Q (p.finish k bad) := by
  induction p with
  | done x => exact hk x h
  | cut => exact hb
  | architect t ih => exact fun n => ih n (h n)
  | builder t ih => exact h.mono fun n hn => ih _ hn

private theorem keepsUntil {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (q : Script A) (stop : A → LabelledGame B) (resume : Script A → LabelledGame B)
    (hs : ∀ x, P x → Keeps f Q (stop x))
    (hr : ∀ t, Keep f P t → Keeps f Q (resume t)) (h : Keep f P q) :
    Keeps f Q (q.untilCut stop resume) := by
  induction q with
  | done x => exact hs x h
  | cut t => exact hr t h
  | architect t ih => exact fun n => ih n (h n)
  | builder t ih => exact h.mono fun n hn => ih _ hn

private def pairProperty {A B : Type} (P : A → Prop) (Q : B → Prop) :
    Option (A × B × Bool) → Prop
  | none => True
  | some (x,y,_) => P x ∧ Q y

private theorem keepsInterleave {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (p : Script A) (q : Script B) (hp : Keep f P p) (hq : Keep f Q q) :
    Keeps f (pairProperty P Q) (p.interleave q) := by
  induction p generalizing q with
  | done x => exact keepsFinish _ _ _ _ _ _ trivial hq fun _ hy => ⟨hp,hy⟩
  | architect t ih => exact fun n => ih n q (hp n) hq
  | builder t ih => exact hp.mono fun n hn => ih _ q hn hq
  | cut t ih =>
    apply keepsUntil f Q _ q _ _ _ _ hq
    · intro y hy
      exact keepsFinish _ _ _ _ _ _ trivial hp fun _ hx => ⟨hx,hy⟩
    · exact fun r hr => ih r hp hr

private theorem keepsIncreasing {A : Type} (f : ℕ → ℕ) (P : Option A → Prop)
    (hb : P none) (t : LabelledGame (Option A)) (last : ℕ) (h : Keeps f P t) :
    Keeps f P (increasing t last) := by
  induction t generalizing last with
  | terminal => exact h
  | architect t ih => exact fun n => ih n last (h n)
  | builder t ih =>
    apply h.mono
    intro i hi
    change Keeps f P (if last < f i then _ else _)
    split
    · exact ih _ _ hi
    · exact hb


private theorem keepBind {A B : Type} (f : ℕ → ℕ) (P : B → Prop) (p : Script A)
    (g : A → Script B) :
    Keep f P (p.bind g) ↔ Keep f (fun x => Keep f P (g x)) p := by
  induction p with
  | done => rfl
  | cut p ih => exact ih
  | architect t ih | builder t ih => simp only [Script.bind, Keep, ih]


private theorem keepMono' {A : Type} (f : ℕ → ℕ) (p : Script A) (U V : A → Prop)
    (uv : ∀ x, U x → V x) (h : Keep f U p) : Keep f V p := by
  induction p with
  | done x => exact uv x h
  | architect t ih => exact fun n => ih n (h n)
  | builder t ih => exact h.mono fun n hn => ih _ hn
  | cut t ih => exact ih h

private theorem keepAll {A : Type} (f : ℕ → ℕ) (p : Script A) : Keep f (fun _ => True) p := by
  induction p with
  | done x => trivial
  | architect t ih => exact ih
  | builder t ih => exact Eventually.of_forall fun n => ih (f n)
  | cut t ih => exact ih

/-- Record the selected child's physical value in the final primary label. -/
def remember {A C : Type} (p : Script A) (k : A → Script C) : Script (A × C) :=
  p.bind fun x => (k x).bind fun y => .done (x,y)

private theorem keepsRemember {A C : Type} (f : ℕ → ℕ) (p : Script A) (k : A → Script C)
    (U : A → Prop) (hp : Keep f U p) : Keep f (fun r => U r.1) (remember p k) := by
  apply (keepBind ..).mpr
  refine keepMono' f p _ _ (fun x hx => ?_) hp
  apply (keepBind ..).mpr
  exact keepMono' f (k x) _ _ (fun _ _ => hx) (keepAll f (k x))

private theorem strengthen {A : Type} (t : LabelledGame A) (f : ℕ → ℕ) (P Q : A → Prop)
    (hp : (t.score P).outcome f true) (hq : Keeps f Q t) :
    (t.score (fun a => P a ∧ Q a)).outcome f true := by
  induction t with
  | terminal a => exact ⟨hp,hq⟩
  | architect t ih => obtain ⟨n,hn⟩ := hp; exact ⟨n,ih n hn (hq n)⟩
  | builder t ih => exact (hp.and hq).mono fun i h => ih _ h.1 h.2

def guarded {A C Z E : Type} (f : ℕ → ℕ) (P : Option E → Prop) {B : Type} (v : View B E)
    (k : A → Script B) : Option ((A × C) × Z × Bool) → Prop
  | none => True
  | some ((x,_),_,_) => ∀ n, Live f P v (k x) n

/-- Protect a continuing external pair during an unrestricted primary pair
win. Its remembered child supplies the same physical x on both games;
the external opponent may still be live with arbitrary future cuts. -/
theorem protectPrimary {B C Z E : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option E → Prop) (v : View B E) (d : ℕ) (b : Bool) (k : Value d → Script B)
    (a : ℕ) (old : Live f P v ((sub d false).bind k) a)
    (main : Value d → Script C) (q : Script Z) (left : Bool) (floor : ℕ)
    (Q : Option ((Value d × C) × Z × Bool) → Prop)
    (live : PairTurn f Q left (remember (sub d b) main) q floor) :
    PairTurn f (fun o => Q o ∧ guarded f P v k o) left (remember (sub d b) main) q floor := by
  let U := fun r : Value d × C => ∀ n, Live f P v (k r.1) n
  let p := remember (sub d b) main
  have hu : Keep f U p := keepsRemember f _ main _ (defer_unmarked f hf P v d b k a old)
  have hu' : Keep f U (if left then p else .cut p) := by cases left <;> exact hu
  let V := fun _ : Z => True
  let t := (if left then p else .cut p).interleave q
  have guard : Keeps f (guarded f P v k) t := by
    have hg := keepsInterleave f U V (if left then p else .cut p) q hu' (keepAll f q)
    have eq : pairProperty U V = guarded f P v k := by
      funext o
      cases o with
      | none => rfl
      | some o => obtain ⟨⟨x,c⟩,z,side⟩ := o; simp [pairProperty,U,V,guarded]
    exact eq ▸ hg
  exact strengthen (increasing t floor) f Q (guarded f P v k) live
    (keepsIncreasing f _ trivial t floor guard)

end W19DormantTransfer
