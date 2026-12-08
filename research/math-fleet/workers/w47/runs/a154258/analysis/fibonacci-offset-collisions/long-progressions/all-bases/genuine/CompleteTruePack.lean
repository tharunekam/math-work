import TruePack00
import TruePack01
import TruePack02
import TruePack03
import TruePack04
import TruePack05
import TruePack06
import TruePack07
import TruePack08
import TruePack09
import TruePack10
import TruePack11
import TruePack12
import TruePack13
import TruePack14
import TruePack15
import TruePack16
import TruePack17
import TruePack18
import TruePack19
import TruePack20
import TruePack21
import TruePack22
import TruePack23
import TruePack24
import TruePack25
import TruePack26
import TruePack27
import TruePack28
import TruePack29
import TruePack30
import TruePack31
import TruePack32
import TruePack33
import TruePack34
import TruePack35
import TruePack36
import TruePack37
import TruePack38
import TruePack39
import TruePack40
import TruePack41
import TruePack42
import TruePack43
import TruePack44
import TruePack45
import TruePack46
import TruePack47
import TruePack48
import TruePack49
import TruePack50
import TruePack51
import TruePack52
import TruePack53
import TruePack54
import TruePack55
import TruePack56
import TruePack57
import TruePack58
import TruePack59
import TruePack60
import TruePack61
import TruePack62
import TruePack63
import Universal10291
import Mathlib.Data.Fintype.Card

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.GenuineProgression
open A154258.SeparatedProgressions A154258.ShiftDifference

private def block : ℕ → ℕ → List Edge × List Edge
  | 0 => Block00.entries
  | 1 => Block01.entries
  | 2 => Block02.entries
  | 3 => Block03.entries
  | 4 => Block04.entries
  | 5 => Block05.entries
  | 6 => Block06.entries
  | 7 => Block07.entries
  | 8 => Block08.entries
  | 9 => Block09.entries
  | 10 => Block10.entries
  | 11 => Block11.entries
  | 12 => Block12.entries
  | 13 => Block13.entries
  | 14 => Block14.entries
  | 15 => Block15.entries
  | 16 => Block16.entries
  | 17 => Block17.entries
  | 18 => Block18.entries
  | 19 => Block19.entries
  | 20 => Block20.entries
  | 21 => Block21.entries
  | 22 => Block22.entries
  | 23 => Block23.entries
  | 24 => Block24.entries
  | 25 => Block25.entries
  | 26 => Block26.entries
  | 27 => Block27.entries
  | 28 => Block28.entries
  | 29 => Block29.entries
  | 30 => Block30.entries
  | 31 => Block31.entries
  | 32 => Block32.entries
  | 33 => Block33.entries
  | 34 => Block34.entries
  | 35 => Block35.entries
  | 36 => Block36.entries
  | 37 => Block37.entries
  | 38 => Block38.entries
  | 39 => Block39.entries
  | 40 => Block40.entries
  | 41 => Block41.entries
  | 42 => Block42.entries
  | 43 => Block43.entries
  | 44 => Block44.entries
  | 45 => Block45.entries
  | 46 => Block46.entries
  | 47 => Block47.entries
  | 48 => Block48.entries
  | 49 => Block49.entries
  | 50 => Block50.entries
  | 51 => Block51.entries
  | 52 => Block52.entries
  | 53 => Block53.entries
  | 54 => Block54.entries
  | 55 => Block55.entries
  | 56 => Block56.entries
  | 57 => Block57.entries
  | 58 => Block58.entries
  | 59 => Block59.entries
  | 60 => Block60.entries
  | 61 => Block61.entries
  | 62 => Block62.entries
  | 63 => Block63.entries
  | _ => fun _ => ([],[])

def pack (k : ℕ) : List Edge × List Edge := block (k/16) (k%16)
def input (k : ℕ) := 1018081+k*10291

private theorem blocks (b : Fin 64) (i : Fin 16) :
    full (input (16*b.val+i.val)) (block b.val i.val).1 ∧
    matching (input (16*b.val+i.val)) (block b.val i.val).2 ∧
    11≤(block b.val i.val).1.length := by
  fin_cases b
  · exact Block00.certified i
  · exact Block01.certified i
  · exact Block02.certified i
  · exact Block03.certified i
  · exact Block04.certified i
  · exact Block05.certified i
  · exact Block06.certified i
  · exact Block07.certified i
  · exact Block08.certified i
  · exact Block09.certified i
  · exact Block10.certified i
  · exact Block11.certified i
  · exact Block12.certified i
  · exact Block13.certified i
  · exact Block14.certified i
  · exact Block15.certified i
  · exact Block16.certified i
  · exact Block17.certified i
  · exact Block18.certified i
  · exact Block19.certified i
  · exact Block20.certified i
  · exact Block21.certified i
  · exact Block22.certified i
  · exact Block23.certified i
  · exact Block24.certified i
  · exact Block25.certified i
  · exact Block26.certified i
  · exact Block27.certified i
  · exact Block28.certified i
  · exact Block29.certified i
  · exact Block30.certified i
  · exact Block31.certified i
  · exact Block32.certified i
  · exact Block33.certified i
  · exact Block34.certified i
  · exact Block35.certified i
  · exact Block36.certified i
  · exact Block37.certified i
  · exact Block38.certified i
  · exact Block39.certified i
  · exact Block40.certified i
  · exact Block41.certified i
  · exact Block42.certified i
  · exact Block43.certified i
  · exact Block44.certified i
  · exact Block45.certified i
  · exact Block46.certified i
  · exact Block47.certified i
  · exact Block48.certified i
  · exact Block49.certified i
  · exact Block50.certified i
  · exact Block51.certified i
  · exact Block52.certified i
  · exact Block53.certified i
  · exact Block54.certified i
  · exact Block55.certified i
  · exact Block56.certified i
  · exact Block57.certified i
  · exact Block58.certified i
  · exact Block59.certified i
  · exact Block60.certified i
  · exact Block61.certified i
  · exact Block62.certified i
  · exact Block63.certified i

theorem valid_at (k : Fin 1024) :
    full (input k.val) (pack k.val).1 ∧ matching (input k.val) (pack k.val).2 ∧
      11≤(pack k.val).1.length := by
  have q := blocks ⟨k.val/16,by omega⟩ ⟨k.val%16,by omega⟩
  change full (input (16*(k.val/16)+k.val%16)) (pack k.val).1 ∧
    matching (input (16*(k.val/16)+k.val%16)) (pack k.val).2 ∧
    11≤(pack k.val).1.length at q
  have e : 16*(k.val/16)+k.val%16=k.val := by omega
  rwa [e] at q

theorem all_original_menus (k : Fin 1024) (p : ℕ) :
    Witness (input k.val) p ↔ p∈(pack k.val).1.map Prod.fst :=
  exact_menu (by unfold input; omega) (valid_at k).1

theorem no_shared_prime {i j : Fin 1024} (ij : i.val<j.val) {p : ℕ}
    (a : Witness (input i.val) p) (b : Witness (input j.val) p) : False :=
  Step10291.disjoint ij (by omega) a.2.2 b.2.2

theorem total_full_prime_count : ((List.range 1024).map (fun j => (pack j).1.length)).sum=29646 := by
  decide +kernel

theorem least_full_size_attained : (pack 49).1.length=11 := by decide +kernel

#print axioms valid_at
#print axioms all_original_menus
#print axioms no_shared_prime
#print axioms total_full_prime_count
#print axioms least_full_size_attained
end A154258.GenuineProgression
