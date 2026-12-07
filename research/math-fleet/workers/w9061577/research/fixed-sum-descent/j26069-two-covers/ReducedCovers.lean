import Mathlib

namespace W9061577.Midpoint26069

def fInt : Fin 7 → Fin 5 → ℤ := ![
  ![9857748177, -26212030056, -4156767720, 24672816, -162468575],
  ![10546584592273, -174757359398908, 16491996132, -518788, 1],
  ![-4730715095, 1867456738, -2126337438, 5699822524, -482858732],
  ![56878898788, 179222303410, 19936001886, 745013812, 4578592],
  ![-9142671527, -3197343348, 1809042534, 4262529852, 402498594],
  ![-9089690319, -11495896092, 1216666692, -1890446852, -584149567],
  ![6196086261, 4658278914, -8365288986, 1160152044, -723105980]]

def gInt : Fin 7 → Fin 5 → ℤ := ![
  ![199085209523523471744, 35832669990259284576, 12489232119394562748, -8551448730481080240, -450077231753923536],
  ![7634917709864906853692506092, -960688288865386614757704, 45330926135708942964, -2502435177644856, 56290583148],
  ![-5834215742931417579, 52604858514264013812, -12952050724410353568, -2236479755761212072, 7437513801863226900],
  ![7274199954222410330913, 1106240929181521290708, 64678143586241316888, 3309693977813485704, 77908849186209828],
  ![13582072232405781888, 76013777250957860064, 22624913770664191452, 5144218339114747080, 4056865467183654012],
  ![40411655707329987948, -39029377521693307464, -31611718998577944396, -14197326688112468856, 1367257539269259052],
  ![39979592047120402413, -27366087378665682036, 38545572149664465744, 3501856306523082312, -3696172135503813036]]

def f8 : Fin 7 → Fin 5 → ZMod 8 := ![
  ![1, 0, 0, 0, 1],
  ![1, 4, 4, 4, 1],
  ![1, 2, 2, 4, 4],
  ![4, 2, 6, 4, 0],
  ![1, 4, 6, 4, 2],
  ![1, 4, 4, 4, 1],
  ![5, 2, 6, 4, 4]]

def g8 : Fin 7 → Fin 5 → ZMod 8 := ![
  ![0, 0, 4, 0, 0],
  ![4, 0, 4, 0, 4],
  ![5, 4, 0, 0, 4],
  ![1, 4, 0, 0, 4],
  ![0, 0, 4, 0, 4],
  ![4, 0, 4, 0, 4],
  ![5, 4, 0, 0, 4]]

theorem reduce_coefficients : ∀ i : Fin 7, ∀ k : Fin 5,
    ((fInt i k : ℤ) : ZMod 8)=f8 i k ∧ ((gInt i k : ℤ) : ZMod 8)=g8 i k := by
  decide +kernel

def quartic (c : Fin 5 → ZMod 8) (s t : ZMod 8) :=
  c 0*t^4+c 1*s*t^3+c 2*s^2*t^2+c 3*s^3*t+c 4*s^4

def odd8 (s : ZMod 8) : Prop := s=1 ∨ s=3 ∨ s=5 ∨ s=7

theorem square_values : ∀ w : ZMod 8, w^2=0 ∨ w^2=1 ∨ w^2=4 := by decide +kernel

theorem seven_impossible : ∀ i : Fin 7, ∀ s t : ZMod 8,
    odd8 s ∨ odd8 t →
    let f := quartic (f8 i) s t
    let g := quartic (g8 i) s t
    (f=0 ∨ f=1 ∨ f=4) → g≠2*f ∧ g≠6*f := by
  unfold odd8
  decide +kernel

def alpha (p : ℕ) (theta : ZMod p) (i : Fin 7) : ZMod p :=
  (gInt i 4 : ZMod p)-theta*(fInt i 4 : ZMod p)

def fieldPolynomial {p : ℕ} (x : ZMod p) : ZMod p :=
  x^3-156414^2*x+156414^3*(210768-2*26069^3+2*26069)

def separableRoot {p : ℕ} (x : ZMod p) : Prop :=
  fieldPolynomial x=0 ∧ 3*x^2-156414^2≠0

theorem residue_roots :
    separableRoot (5:ZMod 23) ∧ separableRoot (20:ZMod 31) ∧
    separableRoot (32:ZMod 43) := by unfold separableRoot; decide +kernel

def character {p : ℕ} (a : ZMod p) (nonsquare : Bool) : Prop :=
  a≠0 ∧ ((∃ x : ZMod p, x*x=a) ↔ nonsquare=false)

def chi23 : Fin 7 → Bool := ![false, false, false, true, true, true, true]

theorem check23 : ∀ i : Fin 7, character (alpha 23 5 i) (chi23 i) := by
  unfold character
  decide +kernel

def chi31 : Fin 7 → Bool := ![true, true, false, false, true, true, false]

theorem check31 : ∀ i : Fin 7, character (alpha 31 20 i) (chi31 i) := by
  unfold character
  decide +kernel

def chi43 : Fin 7 → Bool := ![false, true, true, true, true, false, false]

theorem check43 : ∀ i : Fin 7, character (alpha 43 32 i) (chi43 i) := by
  unfold character
  decide +kernel

def signature (i : Fin 7) : Bool × Bool × Bool := (chi23 i,chi31 i,chi43 i)

theorem distinct : ∀ i j : Fin 7, signature i=signature j → i=j := by decide +kernel

theorem nonneutral : ∀ i : Fin 7, signature i≠(false,false,false) := by decide +kernel

end W9061577.Midpoint26069
