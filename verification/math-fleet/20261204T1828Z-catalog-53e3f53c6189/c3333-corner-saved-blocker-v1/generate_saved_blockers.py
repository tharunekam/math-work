#!/usr/bin/env python3
"""Freeze the exact 662 standalone catalog blockers and their physical labels."""
from pathlib import Path
import argparse,hashlib,json,re,tarfile
ROOT=Path(__file__).resolve().parents[1]
CNF_SHA="7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839"
ARCHIVE_SHA="aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612"
PATTERN_SHA="402a893766edc2c38d5913590eb4f4a043bed870df75a8b96367f10f80ff95c2"
HEADER="import CornerBlockerReview\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 20000000\n\nopen Std.Sat\nopen Packing35.PatternNormalizationReview\nopen Packing35.CornerBlockerReview\n\nnamespace Packing35.CornerSavedBlockerReview\n\n/-- The standalone corner input uses row-major hole IDs. -/\ndef holeCode (p : Cell) : ℕ := 1153 + 17 * p.1 + p.2\n\ndef doublePattern (i : Fin 4) : Tile := twoHolePatterns[i.val]!\n\ninductive BlockerKind\n  | triple (i : PatternIndex)\n  | double (i : Fin 4)\n  deriving DecidableEq, Inhabited\n\n/-- A computational literal set: no choice-dependent enumeration is used. -/\ndef literalSet : BlockerKind → Finset (ℕ × Bool)\n  | .triple i => (pattern i).image (fun p => (holeCode p, false))\n  | .double i =>\n      (doublePattern i).image (fun p => (holeCode p, false)) ∪\n      (region \\ doublePattern i).image (fun p => (holeCode p, true))\n\ntheorem doublePattern_card : ∀ i : Fin 4, (doublePattern i).card = 2 := by\n  decide +kernel\n\n/-- Any literal ordering with this exact set has a true physical witness. -/\ntheorem row_physical (a : ℕ → Bool) (H : Tile) (inside : H ⊆ region)\n    (three : H.card = 3) (missing : ∀ i : PatternIndex, H ≠ pattern i)\n    (holes : ∀ p ∈ region, a (holeCode p) = decide (p ∈ H))\n    (kind : BlockerKind) (c : CNF.Clause ℕ) (row : c.toFinset = literalSet kind) :\n    c.eval a = true := by\n  classical\n  cases kind with\n  | triple i =>\n    change c.toFinset = (pattern i).image (fun p => (holeCode p, false)) at row\n    have size := pattern_card i\n    have absent : ¬ pattern i ⊆ H := by\n      intro sub\n      exact (Ne.symm (missing i)) (Finset.eq_of_subset_of_card_le sub (by omega))\n    simp only [Finset.subset_iff, not_forall] at absent\n    obtain ⟨p, hp, hn⟩ := absent\n    have literal : (holeCode p, false) ∈ c.toFinset := by\n      rw [row]\n      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩\n    apply List.any_eq_true.mpr\n    refine ⟨(holeCode p, false), ?_, ?_⟩\n    · simpa only [List.mem_toFinset] using literal\n    · simp [holes p (pattern_inside i hp), hn]\n  | double i =>\n    change c.toFinset =\n      (doublePattern i).image (fun p => (holeCode p, false)) ∪\n      (region \\ doublePattern i).image (fun p => (holeCode p, true)) at row\n    have two := doublePattern_card i\n    have absent : ¬ H ⊆ doublePattern i := by\n      intro sub\n      have bound := Finset.card_le_card sub\n      omega\n    simp only [Finset.subset_iff, not_forall] at absent\n    obtain ⟨p, hp, hn⟩ := absent\n    have literal : (holeCode p, true) ∈ c.toFinset := by\n      rw [row]\n      apply Finset.mem_union_right\n      exact Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨inside hp, hn⟩, rfl⟩\n    apply List.any_eq_true.mpr\n    refine ⟨(holeCode p, true), ?_, ?_⟩\n    · simpa only [List.mem_toFinset] using literal\n    · simp [holes p (inside hp), hp]\n\n/-- Original CNF rows 55858..56519, preserving every literal and its sign. -/\n"
SUFFIX="\ndef savedBlockerFormula : CNF ℕ := ⟨savedRows⟩\n\ntheorem savedRows_size : savedRows.size = 662 := by decide +kernel\n\ntheorem savedKinds_size : savedKinds.size = 662 := by decide +kernel\n\n/-- This checks every saved row against its original catalog-pattern label. -/\ntheorem saved_rows_match : ∀ i : Fin 662,\n    (savedRows[i.val]!).toFinset = literalSet (savedKinds[i.val]!) := by\n  decide +kernel\n\ntheorem saved_blockers_physical (a : ℕ → Bool) (H : Tile) (inside : H ⊆ region)\n    (three : H.card = 3) (missing : ∀ i : PatternIndex, H ≠ pattern i)\n    (holes : ∀ p ∈ region, a (holeCode p) = decide (p ∈ H)) :\n    savedBlockerFormula.eval a = true := by\n  change savedRows.all (fun c => c.eval a) = true\n  apply Array.all_eq_true.mpr\n  intro index bounded\n  have small : index < 662 := by simpa only [savedRows_size] using bounded\n  have row : (savedRows[index]'bounded).toFinset = literalSet (savedKinds[index]!) := by\n    simpa only [getElem!_pos savedRows index bounded] using saved_rows_match ⟨index, small⟩\n  exact row_physical a H inside three missing holes (savedKinds[index]!)\n    (savedRows[index]'bounded) row\n\n#print axioms doublePattern_card\n#print axioms row_physical\n#print axioms savedRows_size\n#print axioms savedKinds_size\n#print axioms saved_rows_match\n#print axioms saved_blockers_physical\n\nend Packing35.CornerSavedBlockerReview\n"
def sha(x): return hashlib.sha256(x).hexdigest()
def main():
    if not __debug__: raise RuntimeError("Assertions are required.")
    ap=argparse.ArgumentParser()
    ap.add_argument("--archive",type=Path,default=ROOT/"c3333-catalog-review/certificate-bundle.tar.gz")
    ap.add_argument("--pattern",type=Path,default=ROOT/"hosted-lean-bridges-v12/derived/PatternCatalogIndex35Review.lean")
    ap.add_argument("--output-dir",type=Path,default=Path(__file__).resolve().parent)
    args=ap.parse_args()
    raw=args.archive.read_bytes();assert sha(raw)==ARCHIVE_SHA
    with tarfile.open(args.archive,"r:gz") as t:
        member=t.getmember("catalog-proof.cnf");assert member.isfile() and member.size==722828
        cnf=t.extractfile(member).read()
    assert sha(cnf)==CNF_SHA
    lines=cnf.splitlines(keepends=True)
    assert lines[0]==b"p cnf 2308 56519\n" and len(lines)==56520
    rows=[]
    for line in lines[55858:56520]:
        r=list(map(int,line.split()));assert r[-1]==0 and 0 not in r[:-1]
        rows.append(r[:-1])
    assert len(rows)==662
    pattern=args.pattern.read_bytes();assert sha(pattern)==PATTERN_SHA
    text=pattern.decode();part=text.split("def catalogRows :",1)[1].split("]",1)[0]
    catalog=[tuple(map(int,m)) for m in re.findall(r"\((\d+), (\d+), (\d+), (\d+)\)",part)]
    assert len(catalog)==658
    mapping={r[0]:k for k,r in enumerate(catalog)};assert len(mapping)==658
    doubles={26:(0,[(0,3),(3,2)]),27:(1,[(2,3),(3,0)]),230:(2,[(0,0),(0,2)]),231:(3,[(0,0),(2,0)])}
    assert set(mapping).isdisjoint(doubles) and set(mapping)|set(doubles)==set(range(662))
    region={(r,c) for r in range(17) for c in range(17)}
    hole=lambda p:1153+17*p[0]+p[1]
    labels=[]
    for original,clause in enumerate(rows):
        if original in mapping:
            k=mapping[original];points=[divmod(code,64) for code in catalog[k][1:]]
            assert len(set(points))==3 and set(points)<=region
            expected={-hole(p) for p in points};labels.append(".triple "+str(k))
        else:
            k,points=doubles[original];points=set(points)
            expected={-hole(p) for p in points}|{hole(p) for p in region-points}
            labels.append(".double "+str(k))
        assert set(clause)==expected and len(clause)==len(expected),(original,clause)
    body=HEADER+"def savedRows : Array (CNF.Clause ℕ) := #[\n"
    body+=",\n".join("  ["+", ".join(f"({abs(v)}, {str(v>0).lower()})" for v in row)+"]" for row in rows)+"\n]\n\n"
    body+="def savedKinds : Array BlockerKind := #[\n"
    body+=",\n".join("  "+label for label in labels)+"\n]\n"+SUFFIX
    args.output_dir.mkdir(parents=True,exist_ok=True)
    (args.output_dir/"CornerSavedBlockerReview.lean").write_text(body)
    record=dict(kind="original_saved_blockers_to_physical_pattern_labels",cnf_sha256=CNF_SHA,archive_sha256=ARCHIVE_SHA,
        pattern_source_sha256=PATTERN_SHA,one_based_rows=[55858,56519],clause_count=662,triple_patterns=658,
        exact_two_hole_patterns=4,two_hole_original_indices=[26,27,230,231],hole_ids=[1153,1441],
        original_slice_sha256=sha(b"".join(lines[55858:56520])),ordered_rows_and_literal_sets_match=True,
        generated_module="CornerSavedBlockerReview.lean",generated_sha256=sha(body.encode()),
        generated_bytes=len(body.encode()),kernel_checked=False,official_checked=False,full_target=False)
    (args.output_dir/"SAVED-BLOCKER-SOURCE.json").write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps(record))
if __name__=="__main__":main()
