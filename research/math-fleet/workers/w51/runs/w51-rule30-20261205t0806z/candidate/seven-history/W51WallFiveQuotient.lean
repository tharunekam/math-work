import W51WallFiveMinimum

/-! The 1024 defining states admit a 78-state quotient. Every pair of
different quotient states has a one-bit continuation on which it
stays different; repeating that choice distinguishes it for any
prescribed future horizon. -/
namespace W51.WallFiveQuotient

open W51.WallCascade W51.WallFiveMinimum

private def get (table n : Nat) := (table >>> (7*n))%128
def color (s : Nat) := get 0x83420c3c7cf1d083420c3670d9a829a0a484f213a829a0a47f01fbe083420c3c7cf1d083420c3670d9a76f1dba7a99ea476f1dba44e5138891624324bc92e89162436c41b0f40650171c147034065017142c509891624324bc92e89162436c41b0f2c14b033064c172c14b032854a13083420c3c7cf1d083420c3670d9a829a0a484f213a829a0a47f01fbe083420c3c7cf1d083420c3670d9a76f1dba7a99ea476f1dba44e513868d5a331c1470368d5a33142c5096ec9bb024bc92e6ec9bb06c41b0f68d5a331c1470368d5a33142c50908bc22e62c98b008bc22e58b562b0928249993664b09282498f223c654995241c147035499524142c5090928249993664b09282498f223c62c14b034a992a42c14b03448d121891624324bc92e89162436c41b0f40650171c147034065017142c509891624324bc92e89162436c41b0f2c14b033064c172c14b032854a130928249993664b09282498f223c654995241c147035499524142c5090928249993664b09282498f223c62c14b034a992a42c14b03448d12168d5a331c1470368d5a33142c5096ec9bb024bc92e6ec9bb06c41b0f68d5a331c1470368d5a33142c50908bc22e62c98b008bc22e58b562b083420c3c7cf1d083420c3670d9a829a0a484f213a829a0a47f01fbe083420c3c7cf1d083420c3670d9a76f1dba7a99ea476f1dba44e5138891624324bc92e89162436c41b0f40650171c147034065017142c509891624324bc92e89162436c41b0f2c14b033064c172c14b032854a13083420c3c7cf1d083420c3670d9a829a0a484f213a829a0a47f01fbe083420c3c7cf1d083420c3670d9a76f1dba7a99ea476f1dba44e513868d5a331c1470368d5a33142c5096ec9bb024bc92e6ec9bb06c41b0f68d5a331c1470368d5a33142c50908bc22e62c98b008bc22e58b562b083420c3c7cf1d083420c3670d9a40650171c147034065017142c509083420c3c7cf1d083420c3670d9a2c14b033064c172c14b032854a1350a5427241490350a5427144050f54995241c147035499524142c50950a5427241490350a5427144050f2c14b034a992a42c14b03448d121083420c3c7cf1d083420c3670d9a40650171c147034065017142c509083420c3c7cf1d083420c3670d9a2c14b033064c172c14b032854a13083420c1c14703083420c142c509222088624149032220886144050f083420c1c14703083420c142c50908142030e2038608142030208080 s
def transition (b : Bool) (q : Nat) := if b
  then get 0x1390509150f522982f6f21346951d1c99a110a264d523c82b968466d15af5864305220ca962614a26864220f8ad9d39767dc3c442c4091470ba03434d8304106050800281 q
  else get 0x140a4ea920a503db92611d2c70919104992512162d20c2481162e68cd60456608920c58a0328589bd88da1b6883dda2747913b702838a126d0173610d04020c20e1804200 q

def advanceCode : Nat → Nat → Bool → Nat
  | 0,_,_ => 0
  | n+1,s,b =>
    let l := s.testBit 1
    let c := s.testBit 0
    4*advanceCode n (s/4) c + 2*c.toNat+(xor b (c || l)).toNat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem diagram : ∀ s : Fin 1024, ∀ b : Bool,
    advanceCode 5 s.val b<1024 ∧ color s.val<78 ∧
      initial (advanceCode 5 s.val b)=dispatch (initial s.val) b ∧
      color (advanceCode 5 s.val b)=transition b (color s.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem separates : ∀ p q : Fin 78, p.val≠q.val →
    transition false p.val≠transition false q.val ∨ transition true p.val≠transition true q.val := by
  decide +kernel

def scalar : List Bool → Nat → Nat
  | [],s => s
  | b::bs,s => scalar bs (advanceCode 5 s b)

theorem simulation (xs : List Bool) (s : Nat) (bound : s<1024) :
    scalar xs s<1024 ∧ run xs (initial s)=initial (scalar xs s) := by
  induction xs generalizing s with
  | nil => exact ⟨bound,rfl⟩
  | cons b bs ih =>
    have facts := diagram ⟨s,bound⟩ b
    obtain ⟨range,eq⟩ := ih (advanceCode 5 s b) facts.1
    refine ⟨range,?_⟩
    change run bs (dispatch (initial s) b)=_
    rw [← facts.2.2.1]
    exact eq

theorem persistent (h a b : Nat) (ha : a<1024) (hb : b<1024) (different : color a≠color b) :
    ∃ extension : List Bool, extension.length=h ∧
      color (scalar extension a)≠color (scalar extension b) := by
  induction h generalizing a b with
  | zero => exact ⟨[],rfl,different⟩
  | succ h ih =>
    have ca := (diagram ⟨a,ha⟩ false).2.1
    have cb := (diagram ⟨b,hb⟩ false).2.1
    have make (v : Bool) (ne : transition v (color a)≠transition v (color b)) :
        ∃ xs : List Bool, xs.length=h+1 ∧ color (scalar xs a)≠color (scalar xs b) := by
      have u := diagram ⟨a,ha⟩ v
      have w := diagram ⟨b,hb⟩ v
      have differentNext : color (advanceCode 5 a v)≠color (advanceCode 5 b v) := by
        rw [u.2.2.2,w.2.2.2]; exact ne
      obtain ⟨tail,size,witness⟩ := ih _ _ u.1 w.1 differentNext
      exact ⟨v::tail,congrArg (fun n : Nat => n+1) size,witness⟩
    rcases separates ⟨_,ca⟩ ⟨_,cb⟩ different with l|r
    · exact make false l
    · exact make true r

def packStack : List Pair → Nat
  | [] => 0
  | (l,c)::xs => 4*packStack xs+2*l.toNat+c.toNat

private theorem decoded : ∀ z : Fin 1024, packStack (initial z.val)=z.val := by decide +kernel

theorem distinct_colors (a b : Nat) (ha : a<1024) (hb : b<1024) (ne : color a≠color b) :
    initial a≠initial b := by
  intro same
  have eq := congrArg packStack same
  rw [decoded ⟨a,ha⟩,decoded ⟨b,hb⟩] at eq
  exact ne (congrArg color eq)

def Marker (front : List Bool) (h : Nat) :=
  ∀ tail : List Bool, tail.length=h → Resets (front++tail)

/-- A marker that works after any prescribed finite waiting time
has already identified a unique quotient class at its own endpoint. -/
theorem same_class (front : List Bool) (h : Nat) (marker : Marker front h)
    (a b : Nat) (ha : a<1024) (hb : b<1024) :
    color (scalar front a)=color (scalar front b) := by
  by_cases same : color (scalar front a)=color (scalar front b)
  · exact same
  · exfalso
    obtain ⟨ra,ea⟩ := simulation front a ha
    obtain ⟨rb,eb⟩ := simulation front b hb
    obtain ⟨tail,len,ne⟩ := persistent h _ _ ra rb same
    obtain ⟨sa,fa⟩ := simulation tail _ ra
    obtain ⟨sb,fb⟩ := simulation tail _ rb
    have forced := marker tail len (initial a) (initial b) (initial_length a) (initial_length b)
    rw [append_run,append_run,ea,eb,fa,fb] at forced
    exact distinct_colors _ _ sa sb ne forced

#print axioms simulation
#print axioms persistent
#print axioms distinct_colors
#print axioms same_class
end W51.WallFiveQuotient
