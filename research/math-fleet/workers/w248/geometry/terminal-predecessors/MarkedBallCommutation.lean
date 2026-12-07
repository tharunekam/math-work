import Std

namespace MO515077.MarkedBalls

universe u
abbrev Region (G : Type u) := G → Prop

def Sub {G : Type u} (A C : Region G) : Prop := ∀ x, A x → C x

def right {G : Type u} (mul : G → G → G) (B A : Region G) : Region G :=
  fun z => ∃ x, A x ∧ ∃ b, B b ∧ mul x b = z

def left {G : Type u} (mul : G → G → G) (B A : Region G) : Region G :=
  fun z => ∃ b, B b ∧ ∃ x, A x ∧ mul b x = z

def iterate {G : Type u} (step : Region G → Region G) (A : Region G) : Nat → Region G
  | 0 => A
  | n+1 => step (iterate step A n)

theorem right_mono {G : Type u} (mul : G → G → G) (B : Region G)
    {A C : Region G} (h : Sub A C) : Sub (right mul B A) (right mul B C) := by
  rintro z ⟨x,hx,b,hb,e⟩
  exact ⟨x,h x hx,b,hb,e⟩

theorem left_mono {G : Type u} (mul : G → G → G) (B : Region G)
    {A C : Region G} (h : Sub A C) : Sub (left mul B A) (left mul B C) := by
  rintro z ⟨b,hb,x,hx,e⟩
  exact ⟨b,hb,x,h x hx,e⟩

theorem left_right (G : Type u) (mul : G → G → G)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (B A : Region G) (z : G) :
    left mul B (right mul B A) z ↔ right mul B (left mul B A) z := by
  constructor
  · rintro ⟨b,hb,y,⟨x,hx,c,hc,rfl⟩,rfl⟩
    exact ⟨mul b x,⟨b,hb,x,hx,rfl⟩,c,hc,assoc b x c⟩
  · rintro ⟨y,⟨b,hb,x,hx,rfl⟩,c,hc,rfl⟩
    exact ⟨b,hb,mul x c,⟨x,hx,c,hc,rfl⟩,(assoc b x c).symm⟩

theorem commute_iterates {G : Type u} (L R : Region G → Region G)
    (lm : ∀ {A C}, Sub A C → Sub (L A) (L C))
    (rm : ∀ {A C}, Sub A C → Sub (R A) (R C))
    (comm : ∀ A, Sub (L (R A)) (R (L A)))
    {A : Region G} (initial : Sub (L A) (R A)) :
    ∀ n, Sub (iterate L A n) (iterate R A n) := by
  have push : ∀ n, Sub (L (iterate R A n)) (R (iterate R A n)) := by
    intro n
    induction n with
    | zero => exact initial
    | succ n ih =>
      intro x hx
      exact rm ih x (comm (iterate R A n) x hx)
  intro n
  induction n with
  | zero => exact fun _ hx => hx
  | succ n ih =>
    intro x hx
    exact push n x (lm ih x hx)

theorem equal_all_balls_iff_one {G : Type u} (mul : G → G → G)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (B A : Region G) :
    (∀ n x, iterate (left mul B) A n x ↔ iterate (right mul B) A n x) ↔
      (∀ x, left mul B A x ↔ right mul B A x) := by
  constructor
  · exact fun h => h 1
  · intro h n x
    exact ⟨commute_iterates (left mul B) (right mul B) (left_mono mul B)
        (right_mono mul B) (fun C z => (left_right G mul assoc B C z).mp)
        (fun z => (h z).mp) n x,
      commute_iterates (right mul B) (left mul B) (right_mono mul B)
        (left_mono mul B) (fun C z => (left_right G mul assoc B C z).mpr)
        (fun z => (h z).mpr) n x⟩

theorem right_origin {G : Type u} (mul : G → G → G) (B A : Region G) :
    ∀ n z, iterate (right mul B) A n z →
      ∃ a, A a ∧ iterate (right mul B) (fun x => x=a) n z := by
  intro n
  induction n with
  | zero =>
    intro z hz
    exact ⟨z,hz,rfl⟩
  | succ n ih =>
    rintro z ⟨x,hx,b,hb,e⟩
    obtain ⟨a,ha,hw⟩ := ih x hx
    exact ⟨a,ha,x,hw,b,hb,e⟩

theorem forced_prefix_mem {G : Type u} (mul : G → G → G)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (B A : Region G) (initial : Sub (left mul B A) (right mul B A))
    (g w : G) (k : Nat) (ends : iterate (left mul B) A k w)
    (mandatory : ∀ a, A a → iterate (right mul B) (fun x => x=a) k w → a=g) : A g := by
  have start := commute_iterates (left mul B) (right mul B) (left_mono mul B)
    (right_mono mul B) (fun C z => (left_right G mul assoc B C z).mp) initial k w ends
  obtain ⟨a,ha,walk⟩ := right_origin mul B A k w start
  simpa [mandatory a ha walk] using ha

#print axioms equal_all_balls_iff_one
#print axioms forced_prefix_mem
end MO515077.MarkedBalls
