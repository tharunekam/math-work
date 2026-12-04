/- SPDX-License-Identifier: Apache-2.0
Compare independent enumeration of all positive height-three record tables
with the physical event-word certificates. Each lookup returns its real word.
-/
import W19PhysicalRecordTable
import W19TableEnumeration
import W19TwoLeafWords
import W19ThreeLeafWords
import W19FourLeafWords
import W19CertifiedCover
namespace W19SmallTableLookup
open W19PhysicalRecordTable W19ExactBoard W19ExactWord W19CertifiedCover
abbrev Raw := List ℕ × List ℕ × List Event

def joinGaps (separator : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | head::tail => head ++ tail.flatMap (fun part => separator::part)

def gaps (t : Table) := joinGaps 3 (t.map fun group =>
  joinGaps 2 (group.map fun leaves => List.replicate (leaves-1) 1))

def key (l r : Table) := (gaps l ++ gaps r).foldl (fun v d => 3*v+(d-1)) 0

def probe (es : List Raw) (l r : Table) : Bool :=
  match es[key l r]? with
  | none => false
  | some e => e.1 == digits l && e.2.1 == digits r

def allProbed (n : ℕ) (es : List Raw) : Bool :=
  (W19TableEnumeration.tables n).all fun l =>
    (W19TableEnumeration.tables (n-1)).all fun r => probe es l r

theorem two : allProbed 2 W19TwoLeafWords.entries = true := rfl
theorem three : allProbed 3 W19ThreeLeafWords.entries = true := rfl
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 2048 in
theorem four : allProbed 4 W19FourLeafWords.entries = true := rfl

theorem lookup_mem {es : List Raw} {n : ℕ} {l r : Table} (all : allProbed n es = true)
    (hl : Positive l) (hr : Positive r) (ln : leafCount l=n) (rn : leafCount r=n-1) :
    ∃ e ∈ es, e.1=digits l ∧ e.2.1=digits r := by
  have le : l∈W19TableEnumeration.tables n := ln ▸ W19TableEnumeration.complete hl
  have re : r∈W19TableEnumeration.tables (n-1) := rn ▸ W19TableEnumeration.complete hr
  have probed := List.all_eq_true.mp (List.all_eq_true.mp all l le) r re
  cases h : es[key l r]? with
  | none => simp [probe,h] at probed
  | some e =>
    change probe es l r=true at probed
    rw [probe,h] at probed
    exact ⟨e,List.mem_of_getElem? h,by simpa using probed⟩

def liftEntry (e : Raw) : Entry := ⟨e.1,e.2.1,e.2.2⟩

def allEntries : List Entry := (W19TwoLeafWords.entries.map liftEntry) ++
    (W19ThreeLeafWords.entries.map liftEntry) ++ (W19FourLeafWords.entries.map liftEntry)

theorem checked : allEntries.all Checks=true := by
  rw [allEntries,List.all_append,List.all_append]
  change (W19TwoLeafWords.entries.all (fun e => accepts e.1 e.2.1 e.2.2) &&
    W19ThreeLeafWords.entries.all (fun e => accepts e.1 e.2.1 e.2.2) &&
    W19FourLeafWords.entries.all (fun e => accepts e.1 e.2.1 e.2.2))=true
  rw [W19TwoLeafWords.checked,W19ThreeLeafWords.checked,W19FourLeafWords.checked]
  rfl

theorem contains {l r : Table} (hl : Positive l) (hr : Positive r)
    (low : 2 ≤ leafCount l) (high : leafCount l ≤ 4) (eq : leafCount r=leafCount l-1) :
    ∃ e∈allEntries, e.leftRecord=digits l ∧ e.rightRecord=digits r := by
  have cases : leafCount l=2 ∨ leafCount l=3 ∨ leafCount l=4 := by omega
  rcases cases with h|h|h
  · obtain ⟨e,he,a,b⟩ := lookup_mem two hl hr h (eq.trans (congrArg (·-1) h))
    exact ⟨liftEntry e,by simp [allEntries,List.mem_map.mpr ⟨e,he,rfl⟩],a,b⟩
  · obtain ⟨e,he,a,b⟩ := lookup_mem three hl hr h (eq.trans (congrArg (·-1) h))
    exact ⟨liftEntry e,by simp [allEntries,List.mem_map.mpr ⟨e,he,rfl⟩],a,b⟩
  · obtain ⟨e,he,a,b⟩ := lookup_mem four hl hr h (eq.trans (congrArg (·-1) h))
    exact ⟨liftEntry e,by simp [allEntries,List.mem_map.mpr ⟨e,he,rfl⟩],a,b⟩
end W19SmallTableLookup
