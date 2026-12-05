import ExtensionCensusCore

namespace Erdos132.ChunkFrequency

open Erdos132.ExtensionCensus (occurrences rareCount)

/-- Two bits per octal triple encode its number of occurrences of the label. -/
def table : Nat → Nat
  | 0 => 2743103890840491199709018373077878785255634084444442154787815201015721430627654386959592053704666119156947054330384219618844982113878547889567966804963142163328505972115133542455772719710876739493781970974463236976762653188474317423306671903998616480567383229636096877171765584898791912616557673067227819
  | 1 => 10972415563361964798836074248589723289206390351717408620734797720882722001092778085313564449139922842730099864967678387243941681836356938253886405611622700632061736316670374634865661667386278460460275859563187659926875199232167085366512697854440271505035979110920896051993543341202904432395247654916390916
  | 2 => 43889662253447859195393860443008092533882218955116778261614571588321241164844096315714670274547972252016539597400632205438836294255675196809933665493860161738328640426786215569381844608618313842500902106454841663944966951354713622744206953096212985656944857214971423085767357015451467511983269262511833104
  | 3 => 175558649013791440029765612445962744920637957745281792316208155493869689416854135500450838538167712524706211550351598785482482206999177296254523814373770308136598555195579993070416248816890176103136694995165312080441833994612170193025995156213661620038103172522824228744664146183514265110598761644233326656
  | 4 => 702234596055378633510087736484892896591344855635947791592256619336000463729256112841433340408240836621348789052457058777121532764767417702108553597909800569903151746676184288416837682055876194068347917625918557566045499605118745960468765035649401865578814802422633299994387243929675637977628541684870545664
  | 5 => 2808938398172385088273540185422638121025043200868096016428117496494530323635656503387279509645983079777334676751530219524621864526282388124986430888103299100896597962568094211619944913634043523611678460326566107589899820018330993837847720088204617912034225842695557804916758676170113192957111749126989546496
  | 6 => 11236667876942182579384159503938967940001647242160259287085614296650686073734540310449259954354738691559688237974103974961221326440525356756527091649538321215895917577582280831195845360324039795525445109942176691429531412036956159069902286129259244965420931711932648580526074075198256516694308764865452314624
  | 7 => 164788308784340202716539027087545335964650680394429793756970747405247369570388091541742065852683013139423132378026251810798040939917636371930017442651638487178401908700127774228252472117419528961102019809258186607611383511883669457387134317808645658926635886935457105909750429131056603528238713437712182951936
  | _ => 0

def lookup (c w : Nat) : Nat := ((table c) >>> (2*(w%512)))%4

def fast (c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => lookup c w + fast c n (w/512)

theorem three_split (c n w : Nat) :
    occurrences c (n+3) w = occurrences c 3 w + occurrences c n (w/512) := by
  have reduce : w/8/8/8 = w/512 := by omega
  simp only [occurrences,reduce,Nat.add_zero,Nat.add_assoc]

theorem three_mod (c w : Nat) : occurrences c 3 (w%512)=occurrences c 3 w := by
  have x : w%512%8=w%8 := by omega
  have y : w%512/8%8=w/8%8 := by omega
  have z : w%512/8/8%8=w/8/8%8 := by omega
  simp only [occurrences,x,y,z]

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- These eight local facts check all seven usable colours and the spare label. -/
private theorem table0 : ∀ w : Fin 512, lookup 0 w.val = occurrences 0 3 w.val := by decide
private theorem table1 : ∀ w : Fin 512, lookup 1 w.val = occurrences 1 3 w.val := by decide
private theorem table2 : ∀ w : Fin 512, lookup 2 w.val = occurrences 2 3 w.val := by decide
private theorem table3 : ∀ w : Fin 512, lookup 3 w.val = occurrences 3 3 w.val := by decide
private theorem table4 : ∀ w : Fin 512, lookup 4 w.val = occurrences 4 3 w.val := by decide
private theorem table5 : ∀ w : Fin 512, lookup 5 w.val = occurrences 5 3 w.val := by decide
private theorem table6 : ∀ w : Fin 512, lookup 6 w.val = occurrences 6 3 w.val := by decide
private theorem table7 : ∀ w : Fin 512, lookup 7 w.val = occurrences 7 3 w.val := by decide

theorem lookup_correct (c : Fin 8) (w : Nat) : lookup c.val w=occurrences c.val 3 w := by
  let residue : Fin 512 := ⟨w%512,Nat.mod_lt _ (by decide)⟩
  have finite : lookup c.val residue.val=occurrences c.val 3 residue.val := by
    obtain ⟨c,lt⟩ := c
    change lookup c residue.val=occurrences c 3 residue.val
    have choices : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 := by omega
    rcases choices with h|h|h|h|h|h|h|h <;> subst c
    · exact table0 residue
    · exact table1 residue
    · exact table2 residue
    · exact table3 residue
    · exact table4 residue
    · exact table5 residue
    · exact table6 residue
    · exact table7 residue
  simpa only [residue,lookup,Nat.mod_mod,three_mod] using finite

theorem fast_correct (c : Fin 8) (n w : Nat) : fast c.val n w = occurrences c.val (3*n) w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [fast,Nat.mul_succ,three_split,lookup_correct,ih]

def fastRare13 (w : Nat) : Nat :=
  ((List.range 7).filter fun c =>
    let k := fast c 26 w
    decide (0 < k ∧ k ≤ 13)).length

/-- Keep the list and both predicates explicit. Reducing the equality of the
two lengths by generic congruence can normalize every symbolic 78-edge word. -/
theorem fast_rare_eq (w : Nat) : fastRare13 w=rareCount 13 7 w := by
  let good (n : Nat) : Bool := decide (0 < n ∧ n ≤ 13)
  let p (c : Nat) : Bool := good (fast c 26 w)
  let q (c : Nat) : Bool := good (occurrences c (13*(13-1)/2) w)
  have predicate (c : Nat) (hc : c ∈ List.range 7) : p c = q c := by
    have lim : c < 8 := by have := List.mem_range.mp hc; omega
    have edges : 3*26 = 13*(13-1)/2 := by decide
    exact congrArg good ((fast_correct ⟨c,lim⟩ 26 w).trans
      (congrArg (fun n : Nat => occurrences c n w) edges))
  have filtered : (List.range 7).filter p = (List.range 7).filter q :=
    List.filter_congr (p := p) (q := q) (l := List.range 7) predicate
  unfold fastRare13 rareCount
  exact congrArg (fun l : List Nat => l.length) filtered

/-- A named strictly increasing triple avoids evaluating unused colour classes. -/
def small (c w : Nat) : Bool :=
  let n := fast c 26 w
  decide (0<n ∧ n≤13)

def three (w a b c : Nat) : Bool :=
  decide (a<b ∧ b<c ∧ c<7) && small a w && small b w && small c w

private theorem length_three (xs : List Nat) {a b c : Nat} (ab : a<b) (bc : b<c)
    (ha : a∈xs) (hb : b∈xs) (hc : c∈xs) : 3 ≤ xs.length := by
  match xs with
  | [] => simp at ha
  | [u] => simp only [List.mem_singleton] at ha hb hc; omega
  | [u,v] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
    omega
  | _ :: _ :: _ :: rest =>
    change 3 ≤ rest.length+1+1+1
    omega

theorem three_sound {w a b c : Nat} (ok : three w a b c=true) : 3≤rareCount 13 7 w := by
  have all : (a<b ∧ b<c ∧ c<7) ∧ small a w=true ∧ small b w=true ∧ small c w=true := by
    simpa [three,Bool.and_eq_true,and_assoc] using ok
  obtain ⟨⟨ab,bc,ck⟩,ha,hb,hc⟩ := all
  let ids := (List.range 7).filter fun j => small j w
  have mem {x : Nat} (under : x<7) (h : small x w=true) : x∈ids :=
    List.mem_filter.mpr ⟨List.mem_range.mpr under,h⟩
  have bound := length_three ids ab bc (mem (by omega) ha) (mem (by omega) hb) (mem ck hc)
  rw [← fast_rare_eq]
  exact bound

end Erdos132.ChunkFrequency
#print axioms Erdos132.ChunkFrequency.lookup_correct
#print axioms Erdos132.ChunkFrequency.fast_correct
#print axioms Erdos132.ChunkFrequency.fast_rare_eq
#print axioms Erdos132.ChunkFrequency.three_sound
