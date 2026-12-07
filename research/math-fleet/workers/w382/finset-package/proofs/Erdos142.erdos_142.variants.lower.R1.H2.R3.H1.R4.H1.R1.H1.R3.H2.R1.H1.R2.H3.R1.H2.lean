import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos142Capacity23

open OMA.Erdos142Physical.FourTermInterval
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1 (halfWord catalogue)

def Known (s : Nat → Bool) (n word : Nat) : Prop :=
  ∀ i, word.testBit i = true → i < n ∧ s i = true

def aligned (w d : Nat) :=
  ((w &&& (w >>> d)) &&& (w >>> (2*d))) &&& (w >>> (3*d))

def clean (n w : Nat) : Bool :=
  (List.range' 1 ((n-1)/3)).all (fun d => aligned w d == 0)

theorem clean_of_known {n w : Nat} {s : Nat → Bool} (free : Free s n) (known : Known s n w) :
    clean n w = true := by
  apply List.all_eq_true.mpr
  intro d member
  have positive := (List.mem_range'_1.mp member).1
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  have shift (v j : Nat) : (v >>> j).testBit i = v.testBit (i+j) := by
    simp [Nat.testBit_shiftRight,Nat.add_comm]
  simp only [aligned,Nat.testBit_and,shift,Bool.and_eq_true] at bad
  obtain ⟨⟨⟨x,y⟩,z⟩,t⟩ := bad
  exact free i d (by omega) (known _ t).1 (known _ x).2 (known _ y).2
    (known _ z).2 (known _ t).2

theorem extend_known {s : Nat → Bool} {n w j : Nat}
    (known : Known s n w) (fits : j < n) (on : s j = true) : Known s n (w ||| 2^j) := by
  intro i hit
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  rcases hit with old | eq
  · exact known _ old
  · subst i
    exact ⟨fits,on⟩


def walk (bound allowed : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, w, used => decide (used ≤ bound) || !clean 12 w
  | left+1, j, w, used =>
    decide (used + (left+1) ≤ bound) ||
      (walk bound allowed left (j+1) w used &&
        (!allowed.testBit j || walk bound allowed left (j+1) (w ||| 2^j) (used+1)))

theorem count_room (s : Nat → Bool) (j left : Nat) : count s j left ≤ left := by
  induction left generalizing j with
  | zero => simp [count]
  | succ left ih =>
    have tail := ih (j+1)
    cases h : s j <;> simp [count,h] <;> omega

theorem walk_bound {s : Nat → Bool} (free : Free s 12) (bound allowed : Nat)
    (left j w used : Nat) (room : j+left ≤ 12) (fixed : Known s 12 w)
    (support : ∀ i, j ≤ i → i < j+left → s i = true → allowed.testBit i = true)
    (ok : walk bound allowed left j w used = true) : used + count s j left ≤ bound := by
  induction left generalizing j w used with
  | zero =>
    simpa only [walk,clean_of_known free fixed,Bool.not_true,Bool.or_false,
      decide_eq_true_eq,count,Nat.add_zero] using ok
  | succ left ih =>
    by_cases small : used + (left+1) ≤ bound
    · have h := count_room s j (left+1)
      omega
    · simp only [walk,small,decide_false,Bool.false_or,Bool.and_eq_true] at ok
      have rest (i : Nat) (lo : j+1≤i) (hi : i<j+1+left) (on : s i=true) :=
        support i (by omega) (by omega) on
      cases chosen : s j with
      | false =>
        have next := ih (j+1) w used (by omega) fixed rest ok.1
        simpa [count,chosen] using next
      | true =>
        have bit := support j (by omega) (by omega) chosen
        have checked : walk bound allowed left (j+1) (w ||| 2^j) (used+1) = true := by
          simpa [bit] using ok.2
        have next := ih (j+1) (w ||| 2^j) (used+1) (by omega)
          (extend_known fixed (by omega) chosen) rest checked
        simp [count,chosen] <;> omega

private def blocks : Array Nat := #[38113239596217988161764104770895897107372128202066632494631099290900301422864,
  38595588845008238176624187830241206548325300621612525968284037339963397911073,
  45832594882351172417059924424849785702334201936052679605821899093276007477793,
  45862748612140300390665700322237852744124930382611228792209249348133062918962,
  45832712212039067856668837104808424297590127179776003430594938224761176732193,
  46315061460723594203721032675945276968563984637079586896117649277409896383282,
  53552067498172252111964656758762312892552200913762050541785738027136882787122,
  53552184827860147551573569438720951487830723379561560041814087465815615231043,
  45832712212039067856668837104808424297590127179776003430594938224761176732193,
  46286791907792863722254048898906248448737633882673941649757113391409048798002,
  53552067039853158770402151948065358571681124108751605998911599603907335242546,
  53553840815624230612864635924014757571809736295134972065703272421381996041283,
  53552184827860147551573569438720951487808126157485374366558777158622052041522,
  54006264523508219749350893744610318868976317898141002577590725328855547270211,
  61271539655674238465306884281977885761899123086460976934875438537768210551875,
  61271539655674238465331500367208964895728554013931580784222050586492948206659,
  45832712212039067856668837104808424297590127179776003430594938224761176732193,
  46315061460829317871528920164153733738543299599321896904247876273824273220402,
  45862749070466387233305921458829840827693023500567672749254688358254353007410,
  53582103898273484645986046265300721224888969698734241350266740845161682850883,
  53552184827860147551573569438720951487808126157485374366558777158622052041522,
  54034534076544646473968283105449546960196725626413985121509374630708949308483,
  53582221686287466928210653792742368017911022478277043685218527292115228316739,
  54034534534870733316608504242041535043787421503550008570098983720273593066836,
  53552184827860147551573569438720951487808126157485374366558777158622052041522,
  54006264523613943417158781232818775638955632860383312585720952325269924107331,
  53582221227968373586648148982045413697039945673266599142344388868885680772163,
  61273306529698963517205580823171422485002282476934098003912107431762682275156,
  61271657443681227246478301772633478678026125135194745302522616092482927350851,
  61725737139329272019598144174114588860630326861194163715603867779771809490260,
  61271657443681227246478301772633478678026125135194745302522616092482927350851,
  61725737139329272019598144174114588860630332053570251622185179433004452635988,
  45832712212039067856668837104808424297590127179776003430594938224761176732193,
  46315061460829317871528920164153733738543299599321896904247876273824273220402,
  53552067498172252111964656758762312892552200913762050541785738027136882787122,
  53582221227961380085570432656150379934342929360320599728173088281993938228291,
  53552184826062845198813333933913730213741740479761859413741804125187647685426,
  53552184827860174976623376586891531219542960922285792152935594290626000344131,
  53582221686280500851394843934826624101816601008029138615118876350213807952963,
  61271657441883924893744214473089713588400456268203537728539648793933972333908,
  53552184827860147551573569438720951487808126157485374366558777158622052041522,
  54006264523613943417158781232818775638955632860383312585720952325269924107331,
  53582221227961380085176485496233581102599878874860322453077736104539477791811,
  54036307852421469408477657038679174703945273740790484897811185968432288195924,
  61271657441883924893718066267826257403959739457471230349705643059048522994755,
  61271657443681254671134251557106792268468797086746738586732218826013330990420,
  61301693843782459780081217830146108292817877852569693389041575038400353101140,
  61301693843782487204738700110160287772117578902791414219800907822737119339860,
  53552184827860147551573569438720951487808126157485374366558777158622052041522,
  54034534076650397566433652498066260928761298577031267840211715207685148529731,
  53582221686287466928210653792742368017911022478277043685218527292115228316739,
  61301576514094564340890778599213248415106968676443612286230579779022558160212,
  61271657441883924893718066267826257403959739457471230349705643059048522994755,
  61271657441989648561944427205060492891506745592497937908455999544402683192660,
  61301694300311244269987351692039860608056632491746825464296895803217634747732,
  61754007150684819617144621450274903614979551741613202878633879939715236787813,
  61271657443681227246478301772633478678026125135194745302522616092482927350851,
  61725737139435023112063513566731302829173631838092683521684791259130799416660,
  61301693843782459780081217830146108292817877507763468801515984756344791328084,
  61755773566496202312818601937835839617137819922589610836020020978812974429797,
  61271657443681227246478301772633478678026125135194745302522616092482927350851,
  61725737139435023112063519576426035533846431491644715651040572605585949025620,
  61301694302101553228352823865904467078679030185974266673631820976596483138900,
  61755773997855348987228844638818787516830263987595550060991160491586987914853]

def cap (allowed : Nat) := (((blocks[allowed/64]?).getD 0) >>> (4*(allowed%64))) % 16

def tileBlock (p : Nat) :=
  (List.range 64).all (fun i => let a := 64*p+i; walk (cap a) a 12 0 0 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile0 : tileBlock 0 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile1 : tileBlock 1 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile2 : tileBlock 2 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile3 : tileBlock 3 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile4 : tileBlock 4 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile5 : tileBlock 5 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile6 : tileBlock 6 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile7 : tileBlock 7 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile8 : tileBlock 8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile9 : tileBlock 9 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile10 : tileBlock 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile11 : tileBlock 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile12 : tileBlock 12 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile13 : tileBlock 13 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile14 : tileBlock 14 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile15 : tileBlock 15 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile16 : tileBlock 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile17 : tileBlock 17 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile18 : tileBlock 18 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile19 : tileBlock 19 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile20 : tileBlock 20 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile21 : tileBlock 21 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile22 : tileBlock 22 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile23 : tileBlock 23 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile24 : tileBlock 24 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile25 : tileBlock 25 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile26 : tileBlock 26 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile27 : tileBlock 27 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile28 : tileBlock 28 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile29 : tileBlock 29 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile30 : tileBlock 30 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile31 : tileBlock 31 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile32 : tileBlock 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile33 : tileBlock 33 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile34 : tileBlock 34 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile35 : tileBlock 35 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile36 : tileBlock 36 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile37 : tileBlock 37 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile38 : tileBlock 38 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile39 : tileBlock 39 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile40 : tileBlock 40 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile41 : tileBlock 41 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile42 : tileBlock 42 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile43 : tileBlock 43 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile44 : tileBlock 44 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile45 : tileBlock 45 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile46 : tileBlock 46 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile47 : tileBlock 47 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile48 : tileBlock 48 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile49 : tileBlock 49 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile50 : tileBlock 50 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile51 : tileBlock 51 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile52 : tileBlock 52 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile53 : tileBlock 53 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile54 : tileBlock 54 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile55 : tileBlock 55 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile56 : tileBlock 56 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile57 : tileBlock 57 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile58 : tileBlock 58 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile59 : tileBlock 59 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile60 : tileBlock 60 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile61 : tileBlock 61 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile62 : tileBlock 62 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tile63 : tileBlock 63 = true := by decide +kernel

private theorem checkedBlock (p : Nat) (small : p < 64) : tileBlock p = true := by
  interval_cases p <;> first
  | exact tile0
  | exact tile1
  | exact tile2
  | exact tile3
  | exact tile4
  | exact tile5
  | exact tile6
  | exact tile7
  | exact tile8
  | exact tile9
  | exact tile10
  | exact tile11
  | exact tile12
  | exact tile13
  | exact tile14
  | exact tile15
  | exact tile16
  | exact tile17
  | exact tile18
  | exact tile19
  | exact tile20
  | exact tile21
  | exact tile22
  | exact tile23
  | exact tile24
  | exact tile25
  | exact tile26
  | exact tile27
  | exact tile28
  | exact tile29
  | exact tile30
  | exact tile31
  | exact tile32
  | exact tile33
  | exact tile34
  | exact tile35
  | exact tile36
  | exact tile37
  | exact tile38
  | exact tile39
  | exact tile40
  | exact tile41
  | exact tile42
  | exact tile43
  | exact tile44
  | exact tile45
  | exact tile46
  | exact tile47
  | exact tile48
  | exact tile49
  | exact tile50
  | exact tile51
  | exact tile52
  | exact tile53
  | exact tile54
  | exact tile55
  | exact tile56
  | exact tile57
  | exact tile58
  | exact tile59
  | exact tile60
  | exact tile61
  | exact tile62
  | exact tile63

theorem checkedTile (a : Nat) (small : a<4096) : walk (cap a) a 12 0 0 0 = true := by
  have h := List.all_eq_true.mp (checkedBlock (a/64) (by omega)) (a%64)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 64*(a/64) + a%64 = a := by omega
  simpa only [eq] using h

theorem cap_upper {s : Nat → Bool} (free : Free s 12) (a : Nat) (small : a<4096)
    (support : ∀ i, i<12 → s i=true → a.testBit i=true) : count s 0 12 ≤ cap a := by
  have fixed : Known s 12 0 := by intro i bit; simp at bit
  simpa only [Nat.zero_add] using walk_bound free (cap a) a 12 0 0 0 (by decide) fixed
    (fun i _ hi on => support i (by omega) on) (checkedTile a small)


def Locked (s : Nat → Bool) (b : Nat) : Prop :=
  ∀ i, b.testBit i = true → s i = false

theorem locked_zero (s : Nat → Bool) : Locked s 0 := by
  intro i hit
  simp at hit

theorem locked_or {s : Nat → Bool} {a b : Nat} (x : Locked s a) (y : Locked s b) :
    Locked s (a ||| b) := by
  intro i bit
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with u | v
  · exact x i u
  · exact y i v

def extra (w j : Nat) : List Nat → Nat
  | [] => 0
  | d::ds =>
    if w.testBit (j-2*d) && w.testBit (j-d)
    then 2^(j+d) ||| extra w j ds else extra w j ds

def updates (w j : Nat) := extra w j (List.range' 1 (min (j/2) (89-j)))

theorem extra_sound {s : Nat → Bool} (free : Free s 90) {w j : Nat}
    (known : Known s 90 w) (selected : s j = true) (ds : List Nat)
    (legal : ∀ d ∈ ds, 0<d ∧ 2*d≤j ∧ j+d<90) : Locked s (extra w j ds) := by
  induction ds with
  | nil => exact locked_zero s
  | cons d ds ih =>
    have tail := ih (fun e h => legal e (List.mem_cons_of_mem _ h))
    have room := legal d (by simp)
    cases a : w.testBit (j-2*d) <;> cases b : w.testBit (j-d)
    all_goals simp only [extra,a,b,Bool.false_and,Bool.true_and,Bool.false_eq_true,
      if_false,if_true]
    any_goals exact tail
    apply locked_or _ tail
    intro i bit
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    have u := (known _ a).2
    have v := (known _ b).2
    have e₁ : j-2*d+d = j-d := by omega
    have e₂ : j-2*d+2*d = j := by omega
    have e₃ : j-2*d+3*d = i := by omega
    apply Bool.eq_false_iff.mpr
    intro yes
    exact free (j-2*d) d room.1 (by omega) u (e₁.symm ▸ v)
      (e₂.symm ▸ selected) (e₃.symm ▸ yes)

theorem updates_sound {s : Nat → Bool} (free : Free s 90) {w j : Nat}
    (known : Known s 90 w) (on : s j = true) (inside : j<90) : Locked s (updates w j) := by
  apply extra_sound free known on
  intro d member
  have h := List.mem_range'_1.mp member
  have a := Nat.min_le_left (j/2) (89-j)
  have b := Nat.min_le_right (j/2) (89-j)
  omega

def initial (w : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if w.testBit j then initial w j ||| updates w j else initial w j

theorem initial_sound {s : Nat → Bool} (free : Free s 90) {w : Nat}
    (known : Known s 90 w) (j : Nat) (inside : j ≤ 90) : Locked s (initial w j) := by
  induction j with
  | zero => exact locked_zero s
  | succ j ih =>
    cases h : w.testBit j with
    | false => simpa only [initial,h,Bool.false_eq_true,if_false] using ih (by omega)
    | true =>
      simpa only [initial,h,if_true] using
        locked_or (ih (by omega)) (updates_sound free known (known j h).2 (by omega))

theorem physical_bit (s : Nat → Bool) (i n j : Nat) :
    (halfWord s i n).testBit j = (if j<n then s (i+j) else false) := by
  induction n generalizing i j with
  | zero => simp [halfWord]
  | succ n ih =>
    cases j with
    | zero =>
      cases h : s i <;> simp [halfWord,h,Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ,halfWord]
      have div : ((if s i = true then 1 else 0) + 2 * halfWord s (i+1) n)/2
          = halfWord s (i+1) n := by split <;> omega
      rw [div,ih]
      simp only [Nat.succ_lt_succ_iff]
      have add : i+1+j = i+(j+1) := by omega
      rw [add]

theorem half_known (s : Nat → Bool) : Known s 90 (halfWord s 0 45) := by
  intro i hit
  rw [physical_bit] at hit
  by_cases fits : i<45
  · exact ⟨by omega, by simpa [fits] using hit⟩
  · simp [fits] at hit


def crop (s : Nat → Bool) (j i : Nat) : Bool := decide (j ≤ i ∧ i < 90) && s i

theorem crop_facts {s : Nat → Bool} {j i : Nat} (on : crop s j i = true) :
    (j≤i ∧ i<90) ∧ s i=true := by
  simpa only [crop,Bool.and_eq_true,decide_eq_true_eq] using on

theorem crop_free {s : Nat → Bool} (free : Free s 90) (j lo : Nat) :
    Free (fun k => crop s j (lo+k)) 12 := by
  intro a d pos _ x y z t
  have u := crop_facts x
  have v := crop_facts y
  have h := crop_facts z
  have q := crop_facts t
  exact free (lo+a) d pos (by omega) u.2
    (by simpa only [Nat.add_assoc] using v.2)
    (by simpa only [Nat.add_assoc] using h.2)
    (by simpa only [Nat.add_assoc] using q.2)

theorem shift_count (s : Nat → Bool) (lo start n : Nat) :
    count (fun k => s (lo+k)) start n = count s (lo+start) n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [count,ih,Nat.add_assoc]

theorem crop_count (s : Nat → Bool) (j i n : Nat) (after : j≤i) (inside : i+n≤90) :
    count (crop s j) i n = count s i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hi : i<90 := by omega
    have tail := ih (i+1) (by omega) (by omega)
    have atHead : crop s j i = s i := by simp [crop,after,hi]
    simp only [count,atHead,tail]

def supply (j b : Nat) := (2^90-1) ^^^ ((2^j-1) ||| b)

theorem supply_on {s : Nat → Bool} {j b i : Nat} (empty : Locked s b)
    (on : crop s j i = true) : (supply j b).testBit i = true := by
  obtain ⟨⟨lower,upper⟩,selected⟩ := crop_facts on
  have bit : b.testBit i = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    exact Bool.noConfusion (selected.symm.trans (empty i bad))
  have ge : ¬i<j := by omega
  simp [supply,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,upper,ge,bit]

def tile (supplyMask lo : Nat) := (supplyMask >>> lo) % 2^12

theorem masked_tile {s : Nat → Bool} (free : Free s 90) {j b : Nat} (empty : Locked s b)
    (lo : Nat) : count (crop s j) lo 12 ≤ cap (tile (supply j b) lo) := by
  let a := tile (supply j b) lo
  have h := cap_upper (crop_free free j lo) a (Nat.mod_lt _ (by decide)) (by
    intro i room on
    have bit := supply_on empty on
    simpa [a,tile,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,room,Nat.add_comm] using bit)
  simpa only [shift_count,Nat.add_zero] using h

def four (a lo : Nat) := cap (tile a lo) + cap (tile a (lo+12)) +
  cap (tile a (lo+24)) + cap (tile a (lo+36))

theorem four_bounds {s : Nat → Bool} (free : Free s 90) {j b : Nat} (empty : Locked s b)
    (lo n : Nat) (before : lo≤j) (within : j+n≤lo+48) (board : j+n≤90) :
    count s j n ≤ four (supply j b) lo := by
  let f := crop s j
  have tileSum : count f lo 48 = count f lo 12 + count f (lo+12) 12 +
      count f (lo+24) 12 + count f (lo+36) 12 := by
    have x := count_append f lo 12 36
    have y := count_append f (lo+12) 12 24
    have z := count_append f (lo+24) 12 12
    simp only [Nat.add_assoc] at x y z ⊢
    omega
  have a := masked_tile free empty lo
  have b₁ := masked_tile free empty (lo+12)
  have c := masked_tile free empty (lo+24)
  have d := masked_tile free empty (lo+36)
  have full : count f lo 48 ≤ four (supply j b) lo := by
    rw [tileSum]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b₁) c) d
  have decomp : (j-lo) + (n + (lo+48-(j+n))) = 48 := by omega
  have h := count_append f lo (j-lo) (n + (lo+48-(j+n)))
  have h₂ := count_append f j n (lo+48-(j+n))
  rw [decomp,show lo+(j-lo)=j by omega] at h
  have mid : count f j n = count s j n := crop_count s j j n (by omega) board
  omega

def tiles (j b : Nat) := min (four (supply j b) 45) (four (supply j b) 42)

theorem tiles_bound {s : Nat → Bool} (free : Free s 90) {j b : Nat} (empty : Locked s b)
    (n : Nat) (low : 45≤j) (room : j+n≤90) : count s j n ≤ tiles j b := by
  exact Nat.le_min.mpr ⟨four_bounds free empty 45 n (by omega) (by omega) room,
    four_bounds free empty 42 n (by omega) (by omega) room⟩


def audit : Nat → Nat → Nat → Nat → Nat → Bool
  | _, _, _, _, 0 => false
  | 0, _, _, _, _+1 => true
  | left+1, j, w, b, need+1 =>
    decide (tiles j b < need+1) ||
      (audit left (j+1) w b (need+1) &&
        (b.testBit j || audit left (j+1) (w ||| 2^j) (b ||| updates w j) need))

theorem audit_sound {s : Nat → Bool} (free : Free s 90) (left j w b need : Nat)
    (low : 45≤j) (room : j+left≤90) (known : Known s 90 w) (empty : Locked s b)
    (enough : need ≤ count s j left) (ok : audit left j w b need = true) : False := by
  induction left generalizing j w b need with
  | zero =>
    cases need with
    | zero => simp [audit] at ok
    | succ n => simp [count] at enough
  | succ left ih =>
    cases need with
    | zero => simp [audit] at ok
    | succ k =>
      have bound := tiles_bound free empty (left+1) low room
      have live : ¬tiles j b < k+1 := by omega
      simp only [audit,live,decide_false,Bool.false_or,Bool.and_eq_true] at ok
      cases chosen : s j with
      | false =>
        have population : k+1 ≤ count s (j+1) left := by simpa [count,chosen] using enough
        exact ih (j+1) w b (k+1) (by omega) (by omega) known empty population ok.1
      | true =>
        have allowed : b.testBit j = false := by
          apply Bool.eq_false_iff.mpr
          intro bit
          exact Bool.noConfusion (chosen.symm.trans (empty j bit))
        have next := extend_known known (by omega) chosen
        have fresh := locked_or empty (updates_sound free known chosen (by omega))
        have population : k ≤ count s (j+1) left := by
          simp [count,chosen] at enough
          omega
        exact ih (j+1) (w ||| 2^j) (b ||| updates w j) k (by omega) (by omega) next fresh
          population (by simpa only [allowed,Bool.false_or] using ok.2)

def verified (w : Nat) : Bool := audit 45 45 w (initial w 45) 18

def Family (ws : List Nat) : Prop := ∀ w ∈ ws, verified w = true

theorem family_of_all {ws : List Nat} (checked : ws.all verified = true) : Family ws :=
  List.all_eq_true.mp checked

theorem family_append {xs ys : List Nat} (a : Family xs) (b : Family ys) : Family (xs++ys) := by
  intro w h
  rcases List.mem_append.mp h with l | r
  · exact a w l
  · exact b w r


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group0 : Family [6226927551415,6226927553431,6226927553435,6226927553437,6376521391195,6384529464493,7476033018971,7484041092269,7498385009047,7498385009051,7498385009053,7573191984871,7589298112231,7745110915255,7805240457399,7812756650167,7813696174263,7820739679975,7940998764263,7950096992059,7950096995899,7951070167991,7951070170007,7951136897255] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group1 : Family [7951136897479,7951137126583,8025788832859,8033796906157,8033927698151,8147039753959,8147039785655,8147238983367,8147239012039,8147239015623,8147239016071,8153134807223,8169088375981,8169219167975,9582948058039,11941525597415,11941525597421,11941544259011,12158448920813,12203286968503,12340727920823,12342797908151,12342799999415,12453838391099] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group2 : Family [12453838394939,12453855102775,12453855102779,12453855102823,12453855102830,12453855106862,12453855106870,12453855106874,12542301705959,12544415635175,12581804947213,12588609733559,12589663101877,12590711018043,12590849502487,12692913232055,12701441304759,12752975673527,12752977766583,12752980912311,12753042774199,12753042782390,12753044865463,12760558966967] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group3 : Family [12765865814199,12766063922035,12769031914423,12769033749431,12769035190967,12769035191015,12769058928986,12769087039671,13431239017399,13449423594421,13651107579623,13837188661687,14168654890811,14176292587323,14184681522035,14184748304187,14208530912999,14208530929211,14208530929267,14212345529015,14212362576797,14402310224055,14404449319095,14411965511863] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group4 : Family [14411999163451,14548667683687,14548668732007,14718410704699,14742029272807,14744180508475,14744181016379,14747872846171,14750551971559,14750552098535,14750552102503,14750618556135,14750618683111,14750618687079,14750622959419,14750622961211,14750744319719,14891936487607,14900411270071,14900464560311,14951998929079,14952001022135,14952004167863,14952066029751] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group5 : Family [14952066037942,14952068121015,14964889069751,14968057004983,14968082184538,14968110295223,14968121888199,14993288611643,14996770018094,14996770018102,14996770018106,15015984830183,15017115662699,15085147044023,15088317530855,15130339777931,15130727565115,15130754619111,15138110315757,15146383969742,15146396441773,15146754196339,15146820978491,15148544298439] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group6 : Family [15148926002491,15148926002539,15162935543527,15162939819835,15162939821627,15170603587303,15174280318407,15178470682987,15178475003053,15178476686791,15178596224462,15178608696493,15178608807367,15178990773563,15178990773611,15178990776683,15178990777399,15178990777403,15178990777435,15178990777451,15178990777459,15179025815271,15179025897019,15179025897075] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group7 : Family [15179025942247,15179025946215,15179025961587,15179191424743,15490221830510,15501821851831,15610480914798,15625513300334,15627392348526,15629725402039,15641479359950,15646660038203,15646676813627,15646680941495,15646680942395,15646690378679,15646936859575,15646944987963,15646944988059,15782032717223,15782979638695,15825574587851,15833605236075,15833613092667] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group8 : Family [15833621882219,15841573803751,15849593964263,15849626867431,15859925937611,15859928012519,15865669770413,15865696945895,15865700091623,15880409649847,15881997528526,15887175123895,15887181415351,15887208547255,15888197985205,15891768674779,15891768675229,15892246431463,15900016952039,15900177229115,15900177229163,15900185085755,15900193875307,15900193982263] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group9 : Family [15900193982311,15900193984118,15900193989943,15900193989991,15900193991798,15900194005355,15900194006371,15900200273719,15900200273767,15902123447143,15902123976043,15902127376187,15902131569467,15902131569523,15902131736941,15902131994989,15902140335982,15902140340014,15902253671735,15902253675575,15902253675579,15902257603947,15902257849703,15902257865063] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group10 : Family [15902265460535,15902265460539,15902265786715,15902273794510,15902273794958,15902274250091,15902274253166,15991448115383,15991564737773,15999976188087,16047286638775,16051510556855,16051512649911,16051515795639,16051577657527,16051577665718,16051579748791,16064400697527,16067568632759,16067593812314,16067621922999,16067855396302,16230239192891,16230266246887] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group11 : Family [16261910824679,16262478501607,16277986630829,16278013806311,16278016952039,16278537443047,16292328311703,16292328311707,16292328311709,16292328317847,16292328317851,16292328317853,16292328319383,16292328319387,16292328319389,16292328319767,16292328319771,16292328319773,16292334610839,16292334610843,16292334610845,16293404282269,16293404289431,16293404289435] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group12 : Family [16293404289437,16293404290327,16293404290331,16293404290333,16293909701015,16294079507918,16294079571310,16294079572429,16294345777591,16294345777627,16294476855757,16294476979595,16294476986763,16294477900183,16294477900187,16294477900189,16294477966734,16294478024078,16294478031239,16294478031243,16294478031245,16294478031246,16294478032142,16304085437299] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group13 : Family [16304085535645,16306032404711,16306269614446,16321124358803,16321325771159,16321325771163,16321325771165,16322097625271,16322398337485,16338113137895,16338113138119,16338117856711,16338151572407,16338176751962,16338176838887,16338179984615,16338248961479,16338286448327,16338286464707,16338303241937,16338355094455,16338355096471,16338355096475,16338355096477] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group14 : Family [16338355104539,16338384456605,16338384588013,16338438335950,18613320522299,19165896116078,19166043210679,19184283767655,19421060795293,19575393196603,19579971077047,20577279411127,20577285702583,20577531069367,20777984039483,20784444475111,21334200288999,21334233712359,21382770152295,21490180889837,21490247474413,21490249504487,21499538545211,21499555256891] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group15 : Family [21504124388279,21563963054651,21563979827771,21593192471789,21593326689517,21593328719591,21593393798381,21593427352813,21608361106669,21609078195943,21672452997863,21672465564599,21672517487207,22487113597879,22497791723323,22499730084711,22736507112349,22787297971099,22925743623837,22967076946615,23008438551223,23010315410589,23010316131565,23010318290157] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group16 : Family [23010349161709,23276062377783,23288058287847,23288074016487,23681674644375,23681674644379,23681674644381,23689204145389,23689270729965,23698579786653,23698586078103,23698586078107,23698586078109,23784747568029,23791190016951,23791524792119,23791726364471,23792349945069,23792351976685,23807384362221,23808101450679,23808101451575,23808101459255,23812077852391] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group17 : Family [23818039856023,23818039856027,23818039856029,23818119748845,23818838870941,23819105209239,23819105209243,23819105209245,23819105239965,23819105241885,23833068078007,23833871254455,23833871255351,23833871256379,23833871256471,23833871256475,23833871256477,23833871257143,23833871265075,23880679558507,23880730220263,23880746993383,23880797263591,23880797324215] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group18 : Family [23880797328055,23880797329063,23880797523307,23880797527339,23882280032439,23882464365463,23882464365467,23882464365469,23882514635659,23882815854775,23883051194830,23883051194842,23883088518022,24305431066807,24316897841626,24406573937006,24442753060411,24442771412539,24442783400887,24442783401787,24540814226523,24629698258283,24629706114875,24681455841646] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group19 : Family [24685595816302,24685599982519,24685599998830,24688392674541,24688466341101,24696109974247,24696270251323,24696270251371,24696278107963,24696287004471,24696287004519,24696287012151,24696287012199,24696293295927,24696293295975,24696293303607,24696293303655,24696293304087,24696293304135,24696551246707,24696551254387,24698216469351,24698216998251,24698224759149] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group20 : Family [24698350626155,24698358482743,24698358482747,24698358808923,24788715773165,24788731501805,24788782357741,24788782877933,24797292399511,24797292399515,24797292399517,24847114587763,24847114634983,24849888972445,24861716908951,24861716908955,24861716908957,24862773874333,24863714945207,24865741938907,24865743440347,24865743440791,24865743440795,24865743440797] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group21 : Family [24865744162029,24865995099031,24865995099035,24865995099037,24865995099549,24865995099805,24891861572845,24906603103975,24906606249703,24906807772087,24906895989997,24907676782198,24907676789878,24907710205550,24907710205558,24907710205646,24907710205660,24907710213724,24907710213740,24907710213748,24946125117623,24950092990939,24964646528363,24966766136551] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group22 : Family [24966769281499,24966769281949,24966769282279,24966769282503,24967028804509,24967028805021,24967028805277,24968816730343,24968816730349,24968821154011,24968822655451,24968822655895,24968822655899,24968822655901,24968823319789,24968823377133,25084603411918,25088831269339,25088831270343,25088831270347,25088831270349,25088831270350,25089734554647,25090269329563] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group23 : Family [25090302621851,25090407141021,25090570001803,25090570004891,25090570005787,25090570008731,25090570008971,25152325687015,25154445915559,25154445915565,25156456880311,25158621402343,25158628742887,25158637065959,25158637130983,25158637131379,25158637131491,25160113216679,25162314502363,25163609894426,25165306948663,25165579551415,25166636319671,25166649045661] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group24 : Family [25166681806567,25168898034589,25170871994171,25174979654893,25174981749997,25174981807341,25175012685037,25177146311399,25177186043623,25177189189351,25177219467118,25177329633079,25177329633127,25177420020269,25177420475629,25177424402151,25177424409837,25177424410029,25177424410341,25177424410413,25177437701047,25177454412727,25177454414651,25177454414743] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group25 : Family [25177454414747,25177454414749,25177474733799,25177487316711,25177487318247,25177487318253,25177487836087,25177487837659,25177487838011,25177487838067,25177487838103,25177487838107,25177487838109,25179252806503,25179253335403,25179269437159,25179303458029,25179303458221,25179318879693,25179326202331,25179326203243,25179326203339,25179326203619,25179326203691] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group26 : Family [25179326203747,25179326203754,25179327711035,25179339689197,25179361134395,25179369510631,25179459831611,25179493254971,25181405161655,25181405220551,25181407323847,25181408822733,25181413584103,25181413639911,25181413641783,25181413648567,25181413649463,25181413902055,25181413903927,25181415999207,25181416785639,25181417047783,25181417178855,25181417243575] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group27 : Family [25181417244391,25181417244471,25181417244519,25181417252151,25181417252199,25181417572071,25181420326125,25181420326459,25181421375035,25181421378717,25181421378733,25181421378741,25181421378745,25181421385909,25181421841639,25181421899323,25181421906103,25181421906999,25181421962983,25181421964999,25181421970663,25181421972679,25181422028007,25181422028403] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group28 : Family [25181422028515,25181422029467,25181422035127,25181422035175,25181422036023,25181422036071,25181422036083,25181422036086,25181422037143,25181422038039,25181422099693,25181422106341,25181422161467,25181423535031,25181423535847,25181423535927,25181423535975,25181424322279,25181424387303,25181424387811,25181430078007,25181430585911,25181430601783,25181430601787] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group29 : Family [25181430602279,25181447263975,25181447265511,25181447265517,25181447327287,25181447327291,25181453556973,25181453618747,25181455129837,25181455136485,25181455191611,25181665300023,25181665300027,25181665300125,25181665306807,25181665307703,25181665307707,25181680908471,25181681028663,25181681030711,25181681031735,25181681031739,25181681031835,25181681032247] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group30 : Family [25181681035447,25181681036343,25181681038391,25181681039415,25181681039419,25181681039515,25181681039539,25181681039545,25181681293879,25181681293883,25181681293979,25181681301559,25181681301563,25181681301689,25181681423031,25181681424567,25181681424951,25181681424955,25181681425047,25181681425051,25181681425053,25181681431197,25181681431221,25181681432631] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group31 : Family [25181681432635,25181681432733,25181681432749,25181681432757,25181681432761,25181681433111,25181681433115,25181681433117,25181681433133,25181681433141,25181681433145,25181681490487,25181681490491,25181681490587,25181681498167,25181681498171,25181681498297,25181685416887,25181685678775,25181698996781,25181699004974,25181714717239,25181714717243,25181714725405] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group32 : Family [25181714725421,25181714725429,25181714725433,25319329377735,25336223217847,25337296894135,25337296959667,25337298958519,25338471587053,25338538171629,25349658318567,25351202346727,25351235835623,25383753887175,25385826464110,25387025745687,25400647727287,25401213678261,25402882609518,25411851982567,25412925658855,25412925724387,25437441897895,25441617386733] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group33 : Family [25456634113479,25456651803885,25456651810533,25461345294055,25463408367335,25467307297243,25467307297687,25467307297691,25467307297693,25467387190509,25467387197677,25469398357735,25473563563579,25473829641453,25478507337447,25482369073627,25483138698807,25483657668667,25483674816199,25483675863763,25486485689773,25486493816551,25486527305447,25486560401127] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group34 : Family [25486577186605,25486577198893,25486577201517,25486577201965,25486577202021,25486830935277,25505951347054,25505955533166,25505961824622,25506085548398,25506085564780,25506089730926,25513890944743,25513890946279,25520743695079,25520845428141,25520936924973,25521058622919,25521117933934,25521192709351,25521192709575,25521192830775,25521192830823,25521192838455] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group35 : Family [25521192838503,25521192840471,25521192840519,25529946998587,25529947000171,25529993991911,25529997661927,25530010765031,25530014435047,25530061095863,25530061096759,25530062697141,25530064705255,25530064765879,25530064769719,25530064770727,25530064964971,25530064969003,25531731628398,25531731806683,25531731807127,25531731807131,25531731807133,25532111066855] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group36 : Family [25532127839975,25532127844070,25533184743143,25533184808675,25537936166125,25537971244603,25537988069179,25537988073019,25537991218987,25538019571895,25538021636279,25538021766199,25538025297319,25538025297325,25538040825655,25538040825703,25538047055591,25538050725607,25538057475815,25538057737639,25538057737645,25538063828711,25538063828846,25538067498727] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group37 : Family [25538067498862,25538069859565,25538070381799,25538070381805,25538070381934,25538070382030,25538086647991,25538086680743,25538088679607,25538088743095,25538091888823,25538115760821,25538116794157,25538117768935,25538117776813,25538117777197,25538117793333,25538117829559,25538117833399,25538117834407,25538117837725,25538117837749,25538117838637,25538117841565] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group38 : Family [25538117841589,25538117842477,25538117857845,25538117857972,25538124060391,25538124076725,25538124083893,25538124084789,25538124084901,25538124148917,25538124149425,25538174079342,26625444631399,26853132736231,26862478034798,26898847188842,27174349177783,27174355469239,27174477958711,27174486476983,27174600836023,27302215159246,27334562582215,27334688386279] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group39 : Family [27334688386285,27334688419015,27385708680935,27402351679207,27402351680743,27402351680749,27402389429485,27402389458375,27403022634215,27403022634439,27403407863021,27406466920685,27406478744123,27406478751803,27406485062327,27406501077917,27406501078813,27674377323367,27674377323374,27825137522407,27825187854055,27867306047671,27867306047719,27935464494823] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group40 : Family [27937578424039,27942257924651,27943758780061,27944691828583,27978031908667,28099047097271,28134431807157,28158975312823,28159226184631,28186610124599,28186610124603,28186610128439,28186610128443,28188762069559,28188762069563,28190497119469,28190909553181,28210124363495,28210342401767,28252909815611,28253194700599,28255340086199,28278981465899,28324479311243] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group41 : Family [28332249849069,28337309781622,28337310800499,28343593207527,28343593207655,28347781355239,28352563161271,28352585174646,28357079353147,28357079354939,28359725315187,28360773076711,28360773076839,28364328436663,28364462103789,28364462132679,28365335069623,28368539594989,28369362521799,28369363011303,28369363011431,28369363013063,28369363013319,28369363043047] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group42 : Family [28369363044039,28369363044070,28369363829479,28369481935031,28369481935079,28369492544967,28369496608374,28372616220103,28372748340679,28373651687143,28373651687271,28373654733751,28373656568759,28373657978599,28373657978727,28373658800941,28384608853387,28390348769083,28392058981837,28392125046155,28392129828583,28416673350583,28416725530807,28417061825998] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group43 : Family [28417061858422,28417061858534,28417192707387,28424154189037,28424155827655,28424155890919,28424189267515,28424206092091,28424206095931,28424209241899,28424271236557,28424287948231,28424342083303,28424649788983,28424658046523,28424659027771,28424691058030,28424708376379,28424723058235,28424725088059,28424725089851,28424725153339,28424725153594,28804620448110] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group44 : Family [28808898630503,28808898638183,28808898638187,28808898638189,28808898638190,28819711018811,28819715147575,28819715147579,28823616619447,28823622910903,28823640638183,28823650042807,28823868277687,28823931016039,28823931023719,28823931023723,28823931023725,28823931023726,28823997866295,28823998128439,28823998128443,28823998259511,28823998310771,28823998325047] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group45 : Family [28823998325095,28823998325107,28823998326839,28823998326887,28823998326899,28823998326902,28840799571515,28840829911991,28841048081335,28841077441463,28841081111479,28841081119669,29027744769387,29027752625979,29075721384775,29075723473735,29083385434683,29083522886935,29083523935255,29086003119931,29086003127611,29086003127659,29086003129435,29087035043053] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group46 : Family [29094156485351,29094169052087,29094199559095,29094205850551,29094223545271,29094223577831,29094232982455,29094316762427,29094316762475,29094324619067,29094333515575,29094333515623,29094333523255,29094333523303,29094339807031,29094339807079,29096262980455,29096263509355,29096271270253,29096397137259,29096404993847,29096404993851,29096405320027,29097335367374] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group47 : Family [29097337464014,29185296920795,29185296921243,29185296921299,29186236445339,29220999905975,29235933479863,29235935609783,29235939771319,29235939803831,29235939804061,29235939804085,29236185138103,29253116431931,29253233383607,29253250156727,29253364941751,29258833734887,29258833734893,29258833735111,29258839909799,29261761456311,29261843237047,29261959103411] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group48 : Family [29261963199415,29261963200987,29261963201339,29261963201395,29261963201431,29261963201435,29261963201437,29262096894427,29431747987259,29436821409398,29443104835303,29484058545614,29487287880343,29487781064859,29488361016950,29488362032758,29488616512907,29488616520075,29495743595191,29495745675959,29495745692215,29495745692342,29495748267579,29495839747351] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group49 : Family [29495840795671,29495856847511,29495873562807,29495873596951,29495873620631,29495877747383,29495877812887,29496228671579,29496236774043,29498319980347,29499084115175,29499351903463,29499351903469,29500400355127,29500400355131,29501103943118,29501104197070,29501104205006,29501205972427,29501228985799,29501237112263,29501237112267,29501237112269,29501237112270] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group50 : Family [29501237366215,29501237366219,29501237366221,29501237366222,29501237374151,29501237374155,29501237374157,29501237374158,29501245918838,29501245922422,29501474088359,29501474088365,29501488639207,29501488639213,29501488639339,29501488639431,29501488639435,29501488639437,29501488639438,29506473345767,29506485912503,29506516419511,29506518549431,29506519466935] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group51 : Family [29506521301943,29506522710967,29506522743479,29506522743709,29506522743733,29506536244151,29506537817015,29506540405687,29506540438199,29506540438247,29506540438429,29506540438453,29506544632759,29506546467767,29506549842871,29506656666551,29506656667367,29506656667447,29506656667495,29506656928183,29506656928219,29508579840871,29508580369771,29508720083419] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group52 : Family [29736584682733,29747704829671,29783856214381,29783872975214,29800805766887,29800822540007,29800822540142,29800929120622,29831192555883,29835488401127,29839690789229,29839707500909,29839764561133,29839774085485,29839782450023,29859391805159,29859609843431,29861723772647,29863404681579,29866403158571,29866403273259,29867444868839,29867662907111,29867700655847] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group53 : Family [29867700657383,29867700657389,29871741934829,29871789966263,29871876152557,29871943261421,29871976815853,29872776034487,29872863707879,29903985267559,29903997858158,29904002044270,29904008335726,29904115298669,29904132059502,29904132075884,29904136242030,29929778139502,29935982677229,29936017755707,29936034580283,29936034584123,29936037730091,29936097236711] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group54 : Family [29936114009831,29936114009966,29936116370669,29936162271925,29936163305261,29936164280039,29936164287917,29936164288301,29936164304437,29936164340663,29936164344503,29936164345511,29936164348829,29936164348853,29936164349741,29936164352669,29936164352693,29936164353581,29936164368949,29936164369076,29936170571495,29936170587829,29936214475703,29936220590446] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group55 : Family [29936243776398,29936297776039,29936297784229,29936305837799,29936398447015,29936406501095,29969669470571,29986256548173,29986577223286,29990832244171,29992860649191,29993540006971,29993540036188,29993540036204,29993540036212,30031969660359,30031969660363,30031969660365,30031969660366,30034231325398,30100128012007,30101776373479,30101776381351,30101776381357] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group56 : Family [30101776381741,30102241941223,30102246135527,30102248232679,30104791951597,30106921441835,30110097872615,30112210228967,30112210230503,30114177585723,30168092904811,30168335268679,30168625780381,30168750247483,30169048419559,30169366801645,30169400225131,30170273239911,30170294088046,30176488243943,30176488247479,30176500810679,30176500845805,30176518293307] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group57 : Family [30176522475307,30176535924283,30176552748859,30176552752699,30176555898667,30176605505335,30176605505383,30176622155495,30176622417319,30176622417325,30176634997991,30176634998215,30176635061710,30176682448615,30176682456493,30176682456877,30176682517405,30176682521245,30176688740071,30176689033645,30178594739047,30178602095163,30178603028845,30178740579607] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group58 : Family [30249039484573,30251392965869,30251846540525,30251850733283,30251980758253,30252047867117,30252081421549,30252509239015,30260297653339,30260679555862,30260689241015,30261455130230,30261509238222,30264982052077,30267738556135,30271708665575,30271926703847,30276220627419,30276220631259,30276220631499,30276220631514,30280296503015,30280430736103,30280514541287] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group59 : Family [30280514561849,30284025534647,30284042246327,30284058795245,30284062988003,30284106826679,30284126428397,30284193012973,30284260121837,30284293676269,30284541097529,30284788602599,30284808480569,30284808484073,30284808484409,30284808484465,30284808484577,30284918425319,30285099210935,30285099276467,30289530489715,30292553607351,30292767933367,30292767934939] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group60 : Family [30292767935291,30292767935347,30292767935383,30292767935387,30292767935389,30292767939229,30292767939469,30292767939484,30292792883546,30293507870407,30293508359911,30293508361927,30293508391655,30293508392647,30293508392678,30293509178087,30293572223671,30293572223719,30293574058679,30293574058727,30293627283639,30293627283687,30293627349171,30293637893575] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group61 : Family [30293641956982,30296996584685,30297021750509,30297021757803,30297028041965,30297029614829,30297063169261,30297079946477,30297088333543,30297088335079,30297088335085,30297088590775,30297088594855,30297088596779,30297088596871,30297088596875,30297088596877,30297088596878,30297194306797,30297797035751,30297803327207,30297851986871,30297851988851,30297851988887] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group62 : Family [30297852004919,30297852004967,30297852004979,30297852004982,30297852005078,30297852051931,30297866666935,30297866668859,30297866668951,30297868501943,30297868503959,30297868731319,30297868732891,30297868733243,30297868733299,30297868733335,30297868733339,30297868733341,30298112035699,30298120162163,30308955528587,30323717836007,30323922748275,30325839693259] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group63 : Family [30325871087047,30325871087051,30325871087053,30325871087054,30325879639670,30325879643254,30331107066599,30331119633335,30331171537847,30331171555943,30333213561703,30333230875319,30340870879415,30341207174606,30348299537645,30348334616123,30348351440699,30348351444539,30348354590507,30348433231085,30348450044087,30348466817207,30348487431911,30348487448245] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group64 : Family [30348531336119,30348560636814,30348614636455,30348622698215,30348863098427,30356886392039,30356886392263,30356891110855,30356922991543,30356924826551,30356941365974,30356943930295,30356943936397,30356943963037,30356950006106,30356953367479,30356953373582,30356978116791,30357022215623,30357059897527,30357192442807,30357192444379,30357192444731,30357192444787] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group65 : Family [30357192444823,30357192444827,30357192444829,30357192448924,30357217392986,30357217608631,30357217614734,30357909810413,30357916543159,30357917699783,30357918067949,30357933687527,30357979972327,30357981529015,30357981530995,30357981531031,30357981547063,30357981547111,30357981547123,30357981547126,30357981547222,30357981553366,30357981554798,30357981554806] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group66 : Family [30357981554870,30357981554902,30357981554918,30357998044087,30357998046067,30357998046103,30357998568119,30357998568167,30358043503847,30358043503853,30358043504071,30358047722951,30358051630535,30358051630539,30358051630541,30358051630542,30358051693931,30358051761383,30358051761389,30358051793079,30358051793127,30358051794038,30358051794119,30358051794150] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group67 : Family [30358051858611,30358051884487,30358051884491,30358051884493,30358051884494,30358051890407,30358051890413,30358051892423,30358051892427,30358051892429,30358051892430,30358051916999,30358051917253,30358051922151,30358051923143,30358051923174,30358051947883,30358051947979,30358051949963,30358051955819,30358066335431,30358248917875,30358316191115,30358382849486] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group68 : Family [30358383102427,30358383135091,30358383135155,30358383135187,30980443661020,30984639682279,30984655410919,31003643703662,31018995877687,31023424013239,31039822827067,31039853167543,31157986463133,31170096247243,31172235342283,31179363779035,31183785561549,31216819508967,31218722817851,31220961829596,31225165268795,31226768024939,31226775881531,31226789371117] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group69 : Family [31227103630183,31227177027427,31227178534715,31247018230711,31250910811879,31250961143527,31250961159739,31250961159795,31251026600668,31251177150183,31252873433959,31253090801383,31253090802925,31254759509703,31254775238343,31254775759543,31254775759591,31254784697052,31258834243015,31258963875559,31259001625837,31259014207207,31259014223419,31259014223475] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group70 : Family [31259315884903,31259329234663,31259332380391,31259333166823,31259383371495,31259391248227,31259399100135,31259450558267,31259450804078,31259456755357,31259467192039,31259467319095,31259467319143,31259517523687,31259517539899,31259517539955,31259517589191,31259524876091,31259530106599,31259533252327,31259533317831,31259537448173,31276710627127,31276710627175] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group71 : Family [31282934010727,31282958719900,31285038853575,31293179740903,31293193981383,31293252962779,31293252963559,31293252963783,31293297002295,31293297002343,31293305573559,31293313914285,31293320076406,31293326494951,31293326495175,31293340017979,31293340018027,31293347874619,31293353625399,31293353625447,31293353626483,31293353627191,31293353627239,31293353627251] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group72 : Family [31293353627254,31293356771127,31293356771175,31293356778807,31293356778855,31293361882039,31293361882855,31293361882935,31293361882939,31293361882983,31293361882990,31293361884019,31293361884055,31293361884391,31293361884615,31293361884727,31293361884775,31293361884787,31293361884790,31293361884871,31293363062583,31293363062631,31293373945575,31293373961843] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group73 : Family [31293380756407,31293380757223,31293380757303,31293380757307,31293380757351,31293380757358,31293380773603,31293688973031,31293697295287,31293697296103,31293697296183,31293697296231,31293697361127,31293697361523,31293697361635,31293739566007,31293739566903,31293805845559,31293814164759,31293831251767,31293831251815,31293873215035,31293873215091,31293873719095] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group74 : Family [31293873719099,31293873719143,31293873719150,31293873784599,31293880551227,31293889972023,31293889972071,31293889975926,31293889976118,31293897312055,31293897312103,31295286236007,31295286764907,31295291198877,31295294525805,31295359633195,31295420392811,31295425285533,31295425289373,31295425416477,31295425420317,31295428249399,31295428249403,31295428575579] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group75 : Family [31295485404523,31295493261115,31295818912615,31295828067783,31385264332013,31460784711863,31487284413367,31489444416413,31503877538743,31504780101863,31504780101869,31508659246823,31529649472439,31529653633975,31529653635991,31529653635995,31529653635997,31529653666487,31529653666717,31529653666741,31549030861723,31561716295019,31562782164779,31563839048155] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group76 : Family [31563839048605,31564065434446,31564098571165,31565886496999,31565886497005,31565890920667,31565890922653,31565959277390,31576848160951,31580988706363,31581243509563,31581243509659,31623014194571,31630784732397,31651149175702,31655614236475,31655614238267,31655614745915,31655614746041,31667092619959,31667210472150,31667226185334,31667243764438,31671151103431] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group77 : Family [31671283224007,31683143736715,31683147607502,31687639768459,31687639775627,31699152342429,31699181637069,31699187928519,31699187928523,31699187928525,31699187928526,31699253734862,31699254648045,31714287147667,31715260414135,31718479706267,31718523390615,31719549085879,31719551187127,31719553280183,31719555377335,31719556425911,31719851863495,31719851866567] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group78 : Family [31719851875222,31719852023179,31719852030347,31719852055939,31719856024027,31719856024807,31719856024813,31719856024891,31719856024939,31719856025031,31719856025035,31719856025037,31719856025038,31719856049863,31719856056007,31719856057543,31719856057797,31719856087515,31719856089499,31719856089561,31719856122321,31731275926759,31731275926983,31731280645575] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group79 : Family [31731314361271,31731339540826,31731364564423,31731364597149,31731379244487,31731381079495,31731383176903,31731393891559,31731393891565,31731393891691,31731393891783,31731393891787,31731393891789,31731393891790,31731400183239,31731400183243,31731400183245,31731400183246,31731410405851,31731410406301,31731410406631,31731410406855,31731411750343,31731412766151] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group80 : Family [31731412797895,31731448057287,31731460609767,31731460611303,31731460611309,31731460623987,31731460626035,31731460627059,31731460627571,31731466902765,31731466915443,31731466947283,31731517129399,31749395453671,31751043816685,31751298762555,31751515682215,31751515682221,31753526646967,31757182983335,31759754479419,31759754483259,31759754483315,31760819299694] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group81 : Family [31761848146103,31761851155687,31763982664531,31763995057052,31765967801245,31766038451943,31766038453479,31766038453485,31766038485223,31766076202221,31766076231111,31766076720055,31766076722035,31766076722071,31767941760827,31767955250413,31770153693421,31770169422061,31770171835063,31774216078055,31774230318535,31774255810279,31774258956007,31774289299931] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group82 : Family [31774289300711,31774289300935,31774333339447,31774333339495,31774341910711,31774350247790,31774350251437,31774350262747,31774358378215,31774362830702,31774362832103,31774362832327,31774362834349,31774399399735,31774399399783,31774416192827,31774416192875,31774417093559,31774417094375,31774417094455,31774417094459,31774417094503,31774417094510,31774417110755] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group83 : Family [31776322573159,31776323102059,31776327536029,31776395969899,31776395970347,31776395970403,31776395970410,31776397477691,31776410967277,31776529598267,31776543087853,31778483415223,31778485765863,31778487010231,31778490092781,31778490093115,31778491796123,31778493301687,31778493302503,31778493302583,31778493302631,31778494088935,31778494153959,31778494154467] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group84 : Family [31778509866397,31778517162203,31778523323629,31783006591643,31783357007675,31783357011511,31783357011515,31783402936039,31783415731771,31783418664679,31783418925751,31783419383147,31783419383243,31783419387275,31783486756583,31783486768955,31783486772791,31783486772795,31783486772851,31783537088231,31783537104443,31783537104499,31783537153735,31783537349558] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group85 : Family [31783537350458,31783593515191,31783727929063,31783753094887,31784488421179,31784492861915,31784492862695,31784492862701,31784492862779,31784492862827,31784492862877,31784492862905,31784492862919,31784492862923,31784492862925,31784492862926,31787351704247,31788416993851,31799995403495,31799995403719,31800000122311,31800033904078,31800052702425,31800113368427] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group86 : Family [31800129754855,31800129756391,31800129756397,31800167505133,31800167534023,31800180086503,31800180088039,31800180088045,31800180100667,31800180100723,31800180102715,31800180102771,31800180103739,31800180103795,31800180104251,31800180104283,31800180104299,31800180104307,31800186379501,31800186392123,31800186392179,31800186395833,31800186395865,31800186395881] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group87 : Family [31800233198519,31800236606135,31800237360055,31800237362071,31800237362075,31800237362077,31800237370139,31800237392567,31800237392797,31800237392821,31800237396781,31800253653917,31800266722205,31800266752925,31800320597229,31800354458230,31800354458326,31800370171510,31800370928877,31800370958023,31800371054391,31800371088919,31800387706093,31800387750614] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group88 : Family [31800387964135,31800387964141,31800387964526,31800387964622,31800387968173,31800387968236,31800387979886,31800387979982,31800387983596,31800388010710,31800388012742,31800396093159,31800396094695,31800396094701,31800400289005,31800400317335,31800400547047,31800400547053,31800400547438,31800400547534,31800400551085,31800421260525,31800421289671,31800433843437] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group89 : Family [31800433872327,31800433872583,31804244732087,31804244996333,31804246888135,31804246894279,31804246894286,31804247256301,31804247877815,31804247952086,31804247968667,31804248361787,31804248361883,31804254752374,31804255569639,31804255601335,31804255601383,31804255602375,31804255603255,31804255603259,31804256814007,31804256815579,31804256815931,31804256815987] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group90 : Family [31804256816023,31804256816027,31804256816029,31804256823667,31804257174199,31804257174247,31804257175735,31804257176119,31804257176215,31804257181915,31804258943927,31804259471047,31804259896557,31804259896891,31804260956345,31804260956729,31804261376219,31804261542107,31804261599899,31804261605595,31804261607579,31804262616775,31804263042285,31804263105463] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group91 : Family [31804263106279,31804263106359,31804263106407,31804263107035,31804263107479,31804263107483,31804263107485,31804263108039,31804263108295,31804263116371,31804263137975,31804263138023,31804263138205,31804263138229,31804263138934,31804263139015,31804263139046,31804263403207,31804263473371,31804263473819,31804263473875,31804263473882,31804263828717,31804263892711] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group92 : Family [31804263894727,31804263902803,31804263924407,31804263924455,31804263925447,31804263957735,31804263958243,31804263959195,31804263989431,31804263989467,31804263989479,31804263989485,31804263989819,31804263989875,31804263989915,31804263989939,31804263989971,31804263989978,31804263989987,31804263990471,31804263990979,31804279153565,31804279154461,31804279670173] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group93 : Family [31804280671901,31804280671964,31804280679965,31804280680028,31804286965979,31804289060071,31804290107867,31804290108317,31804293127405,31804507343470,31804507351150,31804507351158,31804511303917,31804511334637,31804514796215,31804515192519,31804515207894,31804515290781,31804515320503,31804515321501,31804515322519,31804515323415,31804515323419,31804515323421] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group94 : Family [31804515323527,31804515323541,31804515582647,31804515699406,31804515713719,31804515713767,31804515730126,31804518799927,31804518799931,31804518938683,31804523184823,31804523186743,31804523186747,31804527117239,31804527379127,31804530921070,31804530921078,31804530921159,31804531049143,31804531051159,31804531052055,31804531052167,31804531052181,31804531278775] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group95 : Family [31804531280791,31804531280795,31804531280797,31804531288859,31804531311287,31804531311517,31804531311541,31804531442359,31804531442407,31804531540663,31804531542679,31804531542683,31804531542685,31804531572919,31804531573303,31804531573307,31804531573399,31804531573403,31804531573405,31804531573415,31804531573427,31804531573429,31804531573430,31804547572637] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group96 : Family [31804547573533,31804547589020,31804547589916,31804548459757,31804548500182,31804548506332,31804548583069,31804548591133,31804548620957,31804560640925,31804560671645,31909956727149,31914252573933,31915483740523,31915483740619,31935607938285,31946662151911,31946712356583,31946728085223,31949474904427,31981779979719,31982620183965,31982896230766,31983129471451] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group97 : Family [31983129475546,31984186440043,31984186440139,31999952376174,32006558092743,32007918775581,32008419282381,32034511658221,32058415060711,32059537635691,32066468124391,32066971440871,32066987169511,32067195770599,32068123375979,32068127560551,32068127568235,32070899408109,32072417294699,32094573277550,32103021113710,32103025299822,32103031591278,32103155315054] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group98 : Family [32103155331436,32103159497582,32128801395054,32135005932781,32135007571399,32135007634663,32135041011259,32135057835835,32135057839675,32135060985643,32135120492263,32135137265383,32135137265518,32135139626221,32135185527477,32135186560813,32135187535591,32135187543469,32135187543853,32135187559989,32135187596215,32135187600055,32135187601063,32135187604381] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group99 : Family [32135187604405,32135187605293,32135187608221,32135187608245,32135187609133,32135187624501,32135187624628,32135193827047,32135193843381,32135243845998,32135501532727,32135502825191,32135510771515,32135510773307,32135569493563,32135576831803,32135576833595,32135710792604,32447647915403,32450416221421,32450869796077,32451004013805,32451071122669,32451104677101] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group100 : Family [32455418453229,32459694611693,32459712496567,32459712498589,32460478385782,32460532493774,32463874170093,32463989578989,32464005307629,32464006290669,32464828389613,32466137062637,32466974969287,32470731921127,32471862753643,32479319758567,32479512631015,32479521416503,32479537796839,32480247957307,32480247959099,32483048790199,32483082050797,32483149683949] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group101 : Family [32483216268525,32483283377389,32483316931821,32483702217965,32483811858151,32484122466487,32484122532019,32484742405357,32488302347191,32488501838775,32491576862903,32491722146743,32491906866413,32492532433639,32492596265911,32492597314231,32492597314279,32492650539191,32492650604723,32495784824263,32495916944839,32495971096221,32495971096245,32496051297517] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group102 : Family [32496176995747,32496184990957,32496201833709,32496217562349,32496218545389,32497275536311,32497275538291,32497275538327,32507777457547,32507911675275,32507978784139,32508012338571,32523786063261,32523815357901,32523821649351,32523821649355,32523821649357,32523821649358,32523862903351,32523888368877,32523888385205,32524957003214,32539894134967,32555909647591] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group103 : Family [32555909647815,32555914366407,32555948082103,32555973261658,32555998285255,32555998317981,32556001372343,32556010637031,32556010670263,32556012965319,32556014800327,32556016897735,32556027612391,32556027612397,32556027612523,32556027612615,32556027612619,32556027612621,32556027612622,32556033904071,32556033904075,32556033904077,32556033904078,32556044126683] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group104 : Family [32556044127133,32556044127463,32556044127687,32556045471175,32556046486983,32556046518727,32556067182773,32556081778119,32556094330599,32556094332135,32556094332141,32556100623597,32556100638389,32556100639925,32556100672149,32556146656183,32556180210589,32556313775559,32556313906567,32556939798711,32557005046711,32557071960499,32557074012341,32557074886087] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group105 : Family [32557074886091,32557074886093,32557074886094,32557074949483,32557075048631,32557075114163,32557075205515,32573811136231,32574029174503,32575677537517,32579059846375,32579059846599,32579061811675,32579825044381,32579837627293,32582011329955,32582502057787,32582502061867,32582514641723,32582514645803,32582591846119,32582591973175,32584133254381,32584248663277] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group106 : Family [32584264391917,32584265374951,32584265374957,32584388200247,32584388200251,32584388203367,32584388204087,32584388204091,32584388204147,32584396591975,32584400786279,32584402879415,32584402883431,32584402948723,32584656492263,32584656618423,32584656619319,32584656619323,32584656623159,32584656623163,32584656623399,32584656623403,32584656623405,32584656623406] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group107 : Family [32584656623414,32584656623418,32584656635694,32584656635702,32584656635706,32584656638766,32584656638774,32584656638778,32584656639534,32584656639542,32584656639546,32584669075175,32584669076717,32584669201335,32584669221678,32584669221686,32584669221690,32585398499691,32585470199607,32585470199611,32586209297335,32586293412583,32586295483629,32586297546983] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group108 : Family [32586297610471,32586297610477,32586300883373,32586540145207,32586540145211,32586541177403,32586808560443,32586808564279,32586808564283,32586808564523,32586808564538,32586808578862,32586808578870,32586808578874,32586808580654,32586808580662,32586808580666,32587266171829,32587282908087,32587282916277,32587283039143,32587819402030,32588157049499,32588159015836] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group109 : Family [32588159126429,32588159142620,32588159144858,32588159146525,32588409412845,32588414714807,32588419173277,32588427297719,32588427299741,32588616385363,32588672746423,32588687364967,32588687628829,32588689458103,32588691538871,32588691555127,32588691555131,32588691555175,32588691555182,32588691555187,32588691555254,32588884476855,32588892865463,32588897059767] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group110 : Family [32588899156919,32588943197111,32588953711514,32588953959190,32588953973526,32588955780023,32588955782045,32588955800366,32588955800374,32588955800378,32588955933468,32588956044061,32588956047901,32588956048141,32588956048156,32588956062478,32588956062486,32588956062490,32588956062492,32588956064284,32607634003687,32607640296685,32607640312045,32607990728507] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group111 : Family [32607990732343,32607990732347,32608036656871,32608049452603,32608052385511,32608053103979,32608103765735,32608119494375,32608120477415,32608120538855,32608137320167,32608153048807,32608159389925,32608166680295,32608168777447,32608169826023,32608170809063,32608170869687,32608170870503,32608170870631,32608170873527,32608170873575,32608170874087,32608170874471] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group112 : Family [32608170874535,32608170874567,32608170874595,32608170874597,32608170874598,32608171068779,32608171071290,32608171072811,32608227965291,32608361649895,32608361655611,32608386815719,32609025014123,32609293318507,32609293449515,32611981231031,32611985392567,32611985394583,32611985394587,32611985394589,32611985425079,32611985425309,32611985425333,32612036674279] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group113 : Family [32612064809422,32612065287405,32612539228892,32641994067307,32642248717606,32642651542318,32642651542326,32642651542330,32644195250542,32644796674970,32676168731879,32676168732103,32676171812077,32676173450695,32676173513959,32676205366843,32676206890555,32676222142267,32676223715131,32676223718971,32676225570999,32676226030279,32676226270135,32676226271035] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group114 : Family [32676226272619,32676226272715,32676226275790,32676226276231,32676226276235,32676226276237,32676226276238,32676226276747,32676226864939,32676235707319,32676235708219,32676235709803,32676235709899,32676235713422,32676252858551,32676255217847,32676257052855,32676257282231,32676257310903,32676257412151,32676257412155,32676258363575,32676259150007,32676259346615] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group115 : Family [32676260198583,32676260427959,32676260456631,32676273811001,32676286371559,32676286696811,32676292664557,32676303144679,32676303144814,32676305505517,32676340862407,32676353414887,32676353416423,32676353416429,32676353475511,32676353479351,32676353480359,32676353503924,32676353674603,32676353674699,32676353677774,32676353678635,32676353678731,32676353678755] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group116 : Family [32676353678761,32676358987051,32676358987147,32676358987171,32676358987177,32676359706343,32676359707879,32676359707885,32676359722677,32676359724213,32676359768891,32676359768987,32676359772343,32676359772731,32676359772827,32676359773351,32676359773357,32676359788725,32676359966059,32676359966155,32676359969230,32676359970091,32676359970187,32676359970211] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group117 : Family [32676359970217,32676405740471,32676409902007,32676409904023,32676409904027,32676409904029,32676409934519,32676409934749,32676409934773,32676439294877,32676460174219,32676489534347,32676493204267,32676493204363,32676497922958,32676556152199,32676560058605,32676560058829,32676560091589,32676572859847,32676572892397,32676572896654,32676572929414,32676593899687] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group118 : Family [32676606483874,32676667412023,32676676650811,32676676652603,32676693431863,32676707921521,32676708617579,32676709156663,32676709944947,32676710008435,32676710010419,32676710188855,32676710188859,32676710188903,32676710188910,32676710190443,32676710192942,32676710192950,32676710192954,32676710204275,32676710204983,32676710205235,32676710209078,32676710254195] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group119 : Family [32676735372859,32676742711099,32676742712891,32676743220539,32676743220587,32676759553843,32676767337835,32676768386411,32676768665203,32676768728631,32676768909115,32676768910699,32676768913210,32676769171931,32676769172795,32676769172843,32676769172921,32676769172939,32676769176026,32676808609489,32676819048167,32676835821287,32676876671900,32676886091495] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem group120 : Family [32676886152119,32676886153015,32676886155959,32676886156855,32676886156967,32676886156981,32676886351211,32676886355243,32677322664371,32677324699831,32677326792887,32677592086711] :=
  family_of_all (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem family : Family catalogue :=
  (family_append (family_append (family_append (family_append (family_append (family_append group0 (family_append group1 group2)) (family_append (family_append group3 group4) (family_append group5 group6))) (family_append (family_append (family_append group7 group8) (family_append group9 group10)) (family_append (family_append group11 group12) (family_append group13 group14)))) (family_append (family_append (family_append group15 (family_append group16 group17)) (family_append (family_append group18 group19) (family_append group20 group21))) (family_append (family_append (family_append group22 group23) (family_append group24 group25)) (family_append (family_append group26 group27) (family_append group28 group29))))) (family_append (family_append (family_append (family_append group30 (family_append group31 group32)) (family_append (family_append group33 group34) (family_append group35 group36))) (family_append (family_append (family_append group37 group38) (family_append group39 group40)) (family_append (family_append group41 group42) (family_append group43 group44)))) (family_append (family_append (family_append group45 (family_append group46 group47)) (family_append (family_append group48 group49) (family_append group50 group51))) (family_append (family_append (family_append group52 group53) (family_append group54 group55)) (family_append (family_append group56 group57) (family_append group58 group59)))))) (family_append (family_append (family_append (family_append (family_append group60 (family_append group61 group62)) (family_append (family_append group63 group64) (family_append group65 group66))) (family_append (family_append (family_append group67 group68) (family_append group69 group70)) (family_append (family_append group71 group72) (family_append group73 group74)))) (family_append (family_append (family_append group75 (family_append group76 group77)) (family_append (family_append group78 group79) (family_append group80 group81))) (family_append (family_append (family_append group82 group83) (family_append group84 group85)) (family_append (family_append group86 group87) (family_append group88 group89))))) (family_append (family_append (family_append (family_append group90 (family_append group91 group92)) (family_append (family_append group93 group94) (family_append group95 group96))) (family_append (family_append (family_append group97 group98) (family_append group99 group100)) (family_append (family_append group101 group102) (family_append group103 group104)))) (family_append (family_append (family_append (family_append group105 group106) (family_append group107 group108)) (family_append (family_append group109 group110) (family_append group111 group112))) (family_append (family_append (family_append group113 group114) (family_append group115 group116)) (family_append (family_append group117 group118) (family_append group119 group120)))))))

end OMA.Erdos142Capacity23

open OMA.Erdos142Capacity23 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1.H2 := by
  intro w member s free representation
  subst w
  have known := half_known s
  have empty := initial_sound free known 45 (by decide)
  have checked := family _ member
  by_contra bad
  exact audit_sound free 45 45 _ _ 18 (by decide) (by decide) known empty (by omega) checked
