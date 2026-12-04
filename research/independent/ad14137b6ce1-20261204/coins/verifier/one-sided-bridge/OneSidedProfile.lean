import OneSidedPath

namespace IndependentCoins489584.OneSided

def slot (neg carry : Bool) (r : ℕ) := (2*bitNat neg+bitNat carry)*5+r

/-- Four bits per spare threshold. Zero is an absent state, and codes one
through fifteen represent lower bounds of minus seven through plus seven. -/
def codeAt (profile : ℕ) (o c : Bool) (r : ℕ) := (profile >>> (4*slot o c r)) % 16

def Valid (m : Bool) (bs : List Bool) (profile : ℕ) : Prop :=
  ∀ o c r, r<5 → 0<codeAt profile o c r → Witness m bs o c r (codeAt profile o c r)

def edgeDigit (b upper low : Bool) : Option Digit :=
  match b,upper,low with
  | false,false,false => some .zero
  | false,false,true => some .pos
  | false,true,false => none
  | false,true,true => some .neg
  | true,false,false => some .pos
  | true,false,true => none
  | true,true,false => some .neg
  | true,true,true => some .zero

theorem edgeDigit_sound {b hi lo z} (hz : edgeDigit b hi lo=some z) :
    z.signed=(bitNat b : ℤ)+bitNat lo-2*bitNat hi := by
  cases b <;> cases hi <;> cases lo <;> cases z <;>
    simp_all [edgeDigit,Digit.signed,Digit.p,Digit.n,bitNat]

def moveCode (p : ℕ) (b : Bool) (inc : ℕ) (o upper low : Bool) (r : ℕ) : ℕ :=
  match edgeDigit b upper low with
  | none => 0
  | some z =>
    let req := r+use o z-inc
    if req≥5 then 0 else
      let old := codeAt p o upper req
      if old=0 then 0 else min 15 (old+use o z-use (!o) z)

def post (p : ℕ) (b : Bool) (inc : ℕ) (o low : Bool) (r : ℕ) :=
  max (moveCode p b inc o false low r) (moveCode p b inc o true low r)

theorem move_sound {m bs p} (valid : Valid m bs p) (b : Bool) {inc : ℕ}
    (cap : capacity (bs.length+1)=capacity bs.length+inc) (o upper low : Bool) (r code : ℕ)
    (hp : 0<code) (hle : code≤moveCode p b inc o upper low r) :
    Witness m (b::bs) o low r code := by
  unfold moveCode at hle
  cases edge : edgeDigit b upper low with
  | none => simp [edge] at hle; omega
  | some z =>
    simp only [edge] at hle
    let req := r+use o z-inc
    by_cases big : req≥5
    · change code≤(if req≥5 then 0 else _) at hle
      rw [if_pos big] at hle
      omega
    have small : req<5 := by omega
    change code≤(if req≥5 then 0 else _) at hle
    rw [if_neg big] at hle
    let old := codeAt p o upper req
    by_cases empty : old=0
    · change code≤(if old=0 then 0 else _) at hle
      rw [if_pos empty] at hle; omega
    change code≤(if old=0 then 0 else min 15 (old+use o z-use (!o) z)) at hle
    rw [if_neg empty] at hle
    have occ := valid o upper req small (show 0<old by omega)
    apply witness_step occ b low z (edgeDigit_sound edge) cap
    · dsimp [req]; omega
    · change (code : ℤ)≤(old : ℤ)+use o z-use (!o) z
      have h := hle.trans (min_le_right 15 _)
      omega

theorem post_sound {m bs p} (v : Valid m bs p) (b : Bool) {inc : ℕ}
    (cap : capacity (bs.length+1)=capacity bs.length+inc) (o c : Bool) (r n : ℕ)
    (hn : 0<n) (le : n≤post p b inc o c r) : Witness m (b::bs) o c r n := by
  rcases le_max_iff.mp le with h|h
  · exact move_sound v b cap o false c r n hn h
  · exact move_sound v b cap o true c r n hn h

/-- A transition need only preserve the proposed smaller successor profile. -/
def covers (p q : ℕ) (b : Bool) (inc : ℕ) : Bool :=
  [false,true].all fun o => [false,true].all fun c => (List.range 5).all fun r =>
    decide (codeAt q o c r≤post p b inc o c r)

theorem covers_sound {m bs p q b inc} (v : Valid m bs p)
    (cap : capacity (bs.length+1)=capacity bs.length+inc) (h : covers p q b inc=true) :
    Valid m (b::bs) q := by
  intro o c r hr hp
  apply post_sound v b cap o c r (codeAt q o c r) hp
  simp only [covers,List.all_eq_true,decide_eq_true_eq] at h
  exact h o (by cases o <;> simp) c (by cases c <;> simp) r (List.mem_range.mpr hr)

def acceptsPost (p : ℕ) (inc : ℕ) : Bool :=
  decide (8≤post p true inc false false 0) || decide (8≤post p true inc true false 0)

def Accepts (m : Bool) (bs : List Bool) := ∃ o, Witness m bs o false 0 8

theorem acceptsPost_sound {m bs p inc} (v : Valid m bs p)
    (cap : capacity (bs.length+1)=capacity bs.length+inc) (h : acceptsPost p inc=true) :
    Accepts m (true::bs) := by
  simp only [acceptsPost,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · exact ⟨false,post_sound v true cap false false 0 8 (by decide) h⟩
  · exact ⟨true,post_sound v true cap true false 0 8 (by decide) h⟩

end IndependentCoins489584.OneSided

#print axioms IndependentCoins489584.OneSided.covers_sound
#print axioms IndependentCoins489584.OneSided.acceptsPost_sound
