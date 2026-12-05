module
public import Init
public import Init.Omega
@[expose] public section

namespace A154258.GapRectangle98

def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let p := pair n; (p.2,p.1+p.2)

def value (s t : Nat) : Nat := (pair s).1 + (pair t).1^2

def eligible (s t : Nat) : Prop :=
  2≤s ∧ 2≤t ∧ ((pair s).1%2=1 ∨ (pair t).1%2=1)

private instance (s t : Nat) : Decidable (eligible s t) := by
  unfold eligible
  infer_instance

/-- Bits of the 126 residues of the 337 distinct shifts in the 30-by-15 rectangle modulo 2584. -/
private def residueMask : Nat :=
  58630724823143616607404623083615382701112856395356694483642941664122808244063045876095628812844817100428767209192878175762376485217452993582124876007078097681582083952280539597181442652001967732410588897721539221715148823352530637876304319100804970904723588717552447718592010599577999927687843817970223128347321985965085251836377928671308815158223973326438238285301758327980388662148148239373307397815218033389267709812656494773969950575530339434422513113608355804752046969939004780119954057804958169632423935199330015138238090788186038633360417057325131432496140744485446468462823215079736164446790038752920849624408885836202977169821557421139343847441442103578092863664035086243108945791245628282367712149139391089153153903127569380879684512125739924484535918104967691525886

private def marked (x : Nat) : Bool := residueMask.testBit (x%2584)

private def inspect (s t : Nat) : Bool :=
  if eligible s t then marked (value s t) && !(marked (value s t+98)) else true

private def through (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => through f n && f (n+1)

private theorem lookup (f : Nat → Bool) (n k : Nat) (hk : k≤n)
    (h : through f n=true) : f k=true := by
  induction n with
  | zero =>
    have e : k=0 := by omega
    exact e ▸ h
  | succ n ih =>
    have split := Bool.and_eq_true_iff.mp h
    by_cases e : k=n+1
    · exact e ▸ split.2
    · exact ih (by omega) split.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem certificate : through (fun s => through (inspect s) 15) 30=true := by decide

private theorem colors {s t : Nat} (hs : s≤30) (ht : t≤15) (h : eligible s t) :
    marked (value s t)=true ∧ marked (value s t+98)=false := by
  have checked := lookup (inspect s) 15 t ht
    (lookup (fun i => through (inspect i) 15) 30 s hs certificate)
  unfold inspect at checked
  rw [if_pos h] at checked
  have a := Bool.and_eq_true_iff.mp checked
  refine ⟨a.1,?_⟩
  cases eq : marked (value s t+98) with
  | false => rfl
  | true => simp [eq] at a

theorem separates {s t b u : Nat} (hs : s≤30) (ht : t≤15) (hb : b≤30) (hu : u≤15)
    (ha : eligible s t) (hc : eligible b u) : value s t+98 ≠ value b u := by
  intro e
  have left := (colors hs ht ha).2
  have right := (colors hb hu hc).1
  rw [e,right] at left
  contradiction

#print axioms separates
end A154258.GapRectangle98
