module
prelude
public import PrimitiveSignedCompletion
public import Init.Data.List.Lemmas
public import Init.ByCases
public import Init.Grind
public import Init.GrindInstances.Ring.Int

@[expose] public section
namespace Erdos41.ColoredTripleMoment
open PrimitiveSignedCompletion

private theorem onThree {P : Nat → Prop} {x y z : Nat}
    (hx : P x) (hy : P y) (hz : P z) : On P [x,y,z] := by
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

theorem split_colors {P : Nat → Prop} (bh : BH 3 P) {L R : List Nat}
    (left : On P L) (right : On P R) (disj : ∀ z∈L, z∉R)
    {u v a b x y : Nat} (hu : u∈L) (hv : v∈L) (ha : a∈R) (hb : b∈R)
    (hx : x∈R) (hy : y∈R) :
    v+x+y=u+a+b ↔ v=u ∧ ((x=a ∧ y=b) ∨ (x=b ∧ y=a)) := by
  constructor
  · intro eq
    have perm := bh [v,x,y] [u,a,b] rfl rfl
      (onThree (left _ hv) (right _ hx) (right _ hy))
      (onThree (left _ hu) (right _ ha) (right _ hb))
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
    have mem := perm.mem_iff.mp (show v∈[v,x,y] from .head _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have ev : v=u := by
      rcases mem with h | h | h
      · exact h
      · exact False.elim (disj v hv (h ▸ ha))
      · exact False.elim (disj v hv (h ▸ hb))
    subst v
    have p2 := perm.cons_inv
    have inside := p2.mem_iff.mp (show x∈[x,y] from .head _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with h | h
    · exact ⟨rfl, Or.inl ⟨h, by omega⟩⟩
    · exact ⟨rfl, Or.inr ⟨h, by omega⟩⟩
  · rintro ⟨h,h'⟩
    rcases h' with h' | h' <;> omega

def total (l : List Nat) (f : Nat → Int) : Int :=
  match l with
  | [] => 0
  | x::xs => f x+total xs f

private theorem extSum (l : List Nat) (f g : Nat → Int)
    (eq : ∀ x∈l, f x=g x) : total l f=total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [total,total,eq x (.head _),ih (fun y hy => eq y (.tail _ hy))]

private theorem constZero (l : List Nat) : total l (fun _ => 0)=0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total,ih,Int.zero_add]

private theorem addSum (l : List Nat) (f g : Nat → Int) :
    total l (fun x => f x+g x)=total l f+total l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total,ih]; omega

private theorem timesSum (l : List Nat) (f : Nat → Int) (c : Int) :
    total l (fun x => c*f x)=c*total l f := by
  induction l with
  | nil => simp only [total,Int.mul_zero]
  | cons x l ih => simp only [total,ih,Int.mul_add]

private theorem pick (l : List Nat) (nd : l.Nodup) (a : Nat) (ha : a∈l)
    (g : Nat → Int) : total l (fun x => if x=a then g x else 0)=g a := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons y ys ih =>
    have hp := List.pairwise_cons.mp nd
    have hne : y∉ys := fun h => hp.1 y h rfl
    have nds : ys.Nodup := hp.2
    rcases Decidable.em (y=a) with h | h
    · subst y
      rw [total,if_pos rfl]
      have h0 := extSum ys (fun x => if x=a then g x else 0) (fun _ => 0)
        (fun x hx => if_neg (fun (he : x=a) => hne (he ▸ hx)))
      rw [h0,constZero,Int.add_zero]
    · have ma := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      simp only [total,if_neg h,Int.zero_add,ih nds ma]

private theorem gated (l : List Nat) (p : Prop) [Decidable p] (g : Nat → Int) :
    total l (fun x => if p then g x else 0)=(if p then total l g else 0) := by
  by_cases h : p
  · simp only [if_pos h]
  · simp only [if_neg h,constZero]

private theorem ordered2 (R : List Nat) (nd : R.Nodup) {a b : Nat}
    (ha : a∈R) (hb : b∈R) (w : Nat → Int) :
    total R (fun x => total R (fun y =>
      if x=a ∧ y=b then w x*w y else 0))=w a*w b := by
  calc
    _ = total R (fun x => if x=a then w x*w b else 0) := by
      apply extSum
      intro x _
      by_cases h : x=a
      · simp only [h,true_and,if_true,pick R nd b hb]
      · simp only [h,false_and,if_false,constZero]
    _ = _ := pick _ nd _ ha _

private theorem unordered2 (R : List Nat) (nd : R.Nodup) {a b : Nat}
    (ha : a∈R) (hb : b∈R) (w : Nat → Int) :
    total R (fun x => total R (fun y =>
      if (x=a ∧ y=b) ∨ (x=b ∧ y=a) then w x*w y else 0)) =
    (if a=b then w a*w b else 2*(w a*w b)) := by
  by_cases eq : a=b
  · subst b
    simpa only [or_self,if_true] using ordered2 R nd ha ha w
  · rw [if_neg eq]
    calc
      _ = total R (fun x => total R (fun y =>
                (if x=a ∧ y=b then w x*w y else 0) +
                (if x=b ∧ y=a then w x*w y else 0))) := by
          apply extSum
          intro x _
          apply extSum
          intro y _
          by_cases h : x=a ∧ y=b
          · have hh : ¬(x=b ∧ y=a) := fun q => eq (h.1.symm.trans q.1)
            simp only [if_pos (Or.inl h),if_pos h,if_neg hh,Int.add_zero]
          · by_cases k : x=b ∧ y=a
            · simp only [if_pos (Or.inr k),if_neg h,if_pos k,Int.zero_add]
            · have both : ¬((x=a ∧ y=b) ∨ (x=b ∧ y=a)) := fun z => z.elim h k
              simp only [if_neg both,if_neg h,if_neg k,Int.zero_add]
      _ = _ := by
        simp only [addSum,ordered2 R nd ha hb w,ordered2 R nd hb ha w]
        grind

/-- The full coefficient of a two-right, one-left three-sum for integer weights. -/
theorem coefficient {P : Nat → Prop} (bh : BH 3 P) {L R : List Nat}
    (left : On P L) (right : On P R) (disj : ∀ z∈L, z∉R)
    (nl : L.Nodup) (nr : R.Nodup) {u a b : Nat}
    (hu : u∈L) (ha : a∈R) (hb : b∈R) (f w : Nat → Int) :
    total L (fun v => total R (fun x => total R (fun y =>
      if v+x+y=u+a+b then f v*(w x*w y) else 0))) =
    f u*(if a=b then w a*w b else 2*(w a*w b)) := by
  calc
    _ = total L (fun v => if v=u then
          f v*(if a=b then w a*w b else 2*(w a*w b)) else 0) := by
      apply extSum
      intro v hv
      calc
        _ = total R (fun x => total R (fun y =>
            if v=u then f v*(if (x=a ∧ y=b) ∨ (x=b ∧ y=a) then w x*w y else 0) else 0)) := by
          apply extSum
          intro x hx
          apply extSum
          intro y hy
          have he := split_colors bh left right disj hu hv ha hb hx hy
          split <;> split <;> (try split) <;> grind
        _ = _ := by
          simp only [gated,timesSum,unordered2 R nr ha hb w]
    _ = _ := pick _ nl _ hu _

private theorem subSum (l : List Nat) (f g : Nat → Int) :
    total l (fun x => f x-g x)=total l f-total l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total,ih]; omega

private theorem rowEnergy (R : List Nat) (nr : R.Nodup) {a : Nat} (ha : a∈R)
    (w : Nat → Int) :
    total R (fun b => w a*w b*(if a=b then w a*w b else 2*(w a*w b))) =
      (2*(w a)^2)*total R (fun b => (w b)^2)-(w a)^4 := by
  calc
    _ = total R (fun b => (2*(w a)^2)*(w b)^2 - (if b=a then (w b)^4 else 0)) := by
      apply extSum
      intro b _
      by_cases eq : a=b
      · subst b; grind
      · rw [if_neg eq,if_neg (Ne.symm eq)]
        grind
    _ = _ := by rw [subSum,timesSum,pick R nr a ha]

def fiber (L R : List Nat) (f w : Nat → Int) (s : Nat) : Int :=
  total L (fun v => total R (fun x => total R (fun y =>
    if v+x+y=s then f v*(w x*w y) else 0)))

/-- Exact ordered Fourier energy for one left and two right slots, with arbitrary integer weights. -/
theorem energy {P : Nat → Prop} (bh : BH 3 P) {L R : List Nat}
    (left : On P L) (right : On P R) (disj : ∀ z∈L,z∉R)
    (nl : L.Nodup) (nr : R.Nodup) (f w : Nat → Int) :
    total L (fun u => total R (fun a => total R (fun b =>
        (f u*(w a*w b))*fiber L R f w (u+a+b)))) =
      total L (fun u => (f u)^2) *
        (2*(total R (fun a => (w a)^2))^2-total R (fun a => (w a)^4)) := by
  let m := total R (fun a => (w a)^2)
  let d := total R (fun a => (w a)^4)
  have one (u a : Nat) (hu : u∈L) (ha : a∈R) :
      total R (fun b => (f u*(w a*w b))*fiber L R f w (u+a+b)) =
        (f u)^2*((2*(w a)^2)*m-(w a)^4) := by
    calc
      _ = total R (fun b => (f u)^2*(w a*w b*(if a=b then w a*w b else 2*(w a*w b)))) := by
        apply extSum
        intro b hb
        unfold fiber
        rw [coefficient bh left right disj nl nr hu ha hb f w]
        grind
      _ = _ := by rw [timesSum,rowEnergy R nr ha w]
  have two (u : Nat) (hu : u∈L) :
      total R (fun a => total R (fun b => (f u*(w a*w b))*fiber L R f w (u+a+b))) =
      (2*m^2-d)*(f u)^2 := by
    calc
      _ = total R (fun a => (f u)^2*((2*m)*(w a)^2-(w a)^4)) := by
        apply extSum
        intro a ha
        rw [one u a hu ha]
        grind
      _ = _ := by
        rw [timesSum,subSum,timesSum]
        change (f u)^2*((2*m)*m-d)=(2*m^2-d)*(f u)^2
        grind
  rw [extSum L _ _ two,timesSum]
  exact Int.mul_comm _ _

#print axioms energy

#print axioms split_colors
#print axioms coefficient
end Erdos41.ColoredTripleMoment
