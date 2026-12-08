import Init

namespace E19Sharp

def mass {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x::ys => f x + mass ys f

theorem mass_congr {α : Type} (xs : List α) (f g : α → Nat)
    (eq : ∀ x∈xs,f x=g x) : mass xs f=mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass]
    rw [eq x (by simp),ih (fun y hy => eq y (by simp [hy]))]

theorem mass_add {α : Type} (xs : List α) (f g : α → Nat) :
    mass xs (fun x => f x+g x)=mass xs f+mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass,ih]; omega

theorem mass_zero {α : Type} (xs : List α) : mass xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass,ih,Nat.zero_add]

theorem mass_one {α : Type} (xs : List α) : mass xs (fun _ => 1)=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass,ih,List.length_cons]; omega

theorem swap {α β : Type} (xs : List α) (ys : List β) (w : α → β → Nat) :
    mass xs (fun x => mass ys (w x))=mass ys (fun y => mass xs (fun x => w x y)) := by
  induction xs with
  | nil => exact (mass_zero ys).symm
  | cons x xs ih =>
    change mass ys (w x)+mass xs (fun z => mass ys (w z)) =
      mass ys (fun y => w x y + mass xs (fun z => w z y))
    rw [ih,mass_add]

theorem mass_mono {α : Type} (xs : List α) (f g : α → Nat)
    (le : ∀ x∈xs,f x≤g x) : mass xs f≤mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (le x (by simp)) (ih (fun y hy => le y (by simp [hy])))

theorem unique_color : ∀ c : Fin 11,
    mass (List.finRange 11) (fun k => if c=k then 1 else 0)=1 := by decide +kernel

theorem other_colors : ∀ c : Fin 11,
    mass (List.finRange 11) (fun k => if c=k then 0 else 1)=10 := by decide +kernel

def bit (b p : Nat) : Nat := if b.testBit p then 1 else 0

def atColor (bs : List Nat) (c : Nat → Fin 11) (p : Nat) (k : Fin 11) :=
  mass bs (fun b => if c b=k then bit b p else 0)

theorem point_sum (bs : List Nat) (c : Nat → Fin 11) (p : Nat) :
    mass (List.finRange 11) (atColor bs c p)=mass bs (fun b => bit b p) := by
  unfold atColor
  rw [swap]
  apply mass_congr
  intro b _
  by_cases h : b.testBit p
  · simp only [bit,h,if_true]
    exact unique_color (c b)
  · have z : bit b p = 0 := if_neg h
    rw [z]
    simp only [ite_self,mass_zero]

theorem even_rest (bs : List Nat) (f : Nat → Nat)
    (he : ∀ b∈bs,f b=0 ∨ f b=2) : ∃ q, mass bs f=2*q := by
  induction bs with
  | nil => exact ⟨0,rfl⟩
  | cons b bs ih =>
    obtain ⟨q,eq⟩ := ih (fun a ha => he a (by simp [ha]))
    rcases he b (by simp) with h|h
    · exact ⟨q,by simp only [mass,h,eq,Nat.zero_add]⟩
    · exact ⟨q+1,by simp only [mass,h,eq]; omega⟩

/-- The inequality on point/color incidences is the ordinary proper-color
condition. Each center-containing triple and each ordinary pair contributes
two tips. The extra line is the only block with an odd tip count. -/
theorem odd_transversal_forces_twelve (tips rows : List Nat) (B : Nat)
    (twelve : tips.length=12) (odd : (mass tips (bit B))%2=1)
    (two : ∀ b∈rows,mass tips (bit b)=2)
    (eleven : ∀ p∈tips,bit B p=0 → mass (B::rows) (fun s => bit s p)=11) :
    ¬∃ c : Nat → Fin 11, ∀ p∈tips,∀ col,atColor (B::rows) c p col≤1 := by
  rintro ⟨c,proper⟩
  have cover (p : Nat) (hp : p∈tips) : atColor (B::rows) c p (c B)=1 := by
    have hi := proper p hp (c B)
    by_cases ne : atColor (B::rows) c p (c B)=1
    · exact ne
    · exfalso
      have zero : atColor (B::rows) c p (c B)=0 := by omega
      have outside : bit B p=0 := by
        change (if c B=c B then bit B p else 0)+_=0 at zero
        simp at zero
        omega
      have count := eleven p hp outside
      have cap := mass_mono (List.finRange 11) (atColor (B::rows) c p)
        (fun k => if c B=k then 0 else 1) (by
          intro k _
          by_cases eq : c B=k
          · subst k; simp [zero]
          · simpa only [if_neg eq] using proper p hp k)
      rw [point_sum,count,other_colors] at cap
      omega
  have all := mass_congr tips (fun p => atColor (B::rows) c p (c B)) (fun _ => 1) cover
  rw [mass_one,twelve] at all
  unfold atColor at all
  rw [swap] at all
  change mass tips (fun p => if c B=c B then bit B p else 0) +
    mass rows (fun a => mass tips (fun p => if c a=c B then bit a p else 0))=12 at all
  simp at all
  obtain ⟨q,eq⟩ := even_rest rows
    (fun a => mass tips (fun p => if c a=c B then bit a p else 0)) (by
      intro a ha
      by_cases matched : c a=c B
      · exact Or.inr (by simpa only [if_pos matched] using two a ha)
      · exact Or.inl (by simp only [if_neg matched,mass_zero]))
  rw [eq] at all
  have total : mass tips (bit B) + 2*q = 12 := all
  have parity := congrArg (fun n : Nat => n%2) total
  simp [Nat.add_mod,odd] at parity


private def tips12 : List Nat := (List.range 13).filter (· != 0)

def threeRows : List Nat := [7,12,18,20,25,36,48,66,68,72,80,97,130,132,136,144,160,192,258,260,264,272,288,320,385,514,516,520,528,544,576,640,768,1026,1028,1032,1040,1056,1088,1152,1280,1537,2050,2052,2056,2064,2080,2112,2176,2304,2560,3072,4098,4100,4104,4112,4128,4160,4224,4352,4608,5120,6145]

theorem three_no_eleven : ¬∃ c : Nat → Fin 11,
    ∀ p∈tips12,∀ col,atColor (42::threeRows) c p col≤1 :=
  odd_transversal_forces_twelve tips12 threeRows 42 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def fiveRows : List Nat := [7,12,18,20,25,36,48,66,68,72,80,97,132,144,192,258,260,264,272,288,320,385,516,528,576,768,1026,1028,1032,1040,1056,1088,1152,1280,1537,2050,2052,2056,2064,2080,2112,2176,2304,2560,3072,4098,4100,4104,4112,4128,4160,4224,4352,4608,5120,6145]

theorem five_no_eleven : ¬∃ c : Nat → Fin 11,
    ∀ p∈tips12,∀ col,atColor (682::fiveRows) c p col≤1 :=
  odd_transversal_forces_twelve tips12 fiveRows 682 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end E19Sharp
#print axioms E19Sharp.odd_transversal_forces_twelve
#print axioms E19Sharp.three_no_eleven
#print axioms E19Sharp.five_no_eleven
