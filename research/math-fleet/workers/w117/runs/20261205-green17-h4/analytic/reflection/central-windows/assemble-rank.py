import json
import pathlib
import sys

base = pathlib.Path(__file__).resolve().parent
plan = json.loads((base / "rank-three-selection.json").read_text())
out = pathlib.Path(sys.argv[1])
for group in plan["groups"]:
    char = group["character"]
    pos = group["positive"]
    sites = pos["sites"]
    mask = plan["masks"][char-1]
    name = "Rank3G" + str(char)
    modules = [name+"C"+str(i) for i in range(len(sites))]
    for m in modules:
        assert (out / (m+".olean")).is_file(), m
    rows = ["import "+m for m in modules]+["import GroupsBridge","",f"namespace Green17Mirror280.Groups.{name}",
        "open Green17Mirror280.Single","",f"private def sites : List Nat := {sites}",
        f"private def physical : List (Nat × Bool) := (List.range 17).map (fun j => ({pos['a']}+j*{pos['d']},true))",
        "set_option maxRecDepth 100000 in","set_option maxHeartbeats 0 in",
        f"private theorem row_mem : all279.clauses[{pos['sourceId']-1}]?=some physical := by decide +kernel",
        f"private theorem mask_ok : physical.all (fun l => decide (l.2=true ∧ label {mask} l.1∈sites))=true := by decide +kernel",
        f"theorem impossible : (original {mask} false).Unsat := by",
        f"  apply all_by_cover _ sites (positive_by_row {mask} {pos['sourceId']-1} physical sites row_mem mask_ok)",
        "  exact ⟨"+",".join("Green17Mirror280.Groups."+m+".checked" for m in modules)+",trivial⟩",
        "#print axioms impossible",f"end Green17Mirror280.Groups.{name}"]
    (out / (name+"Root.lean")).write_text("\n".join(rows)+"\n")
root = ["import Rank3G"+str(i)+"Root" for i in range(1,8)]+["import RankThree","",
    "namespace Green17Mirror280.Groups","open Green17Mirror280 Green17Dyadic",
    "theorem seven : ∀ g, (original (masks3 g) false).Unsat := by","  intro g","  fin_cases g"]+[
        f"  · exact Rank3G{i}"+".impossible" for i in range(1,8)]+[
    "theorem canonical_three (r : Fin 278 → Bool) (red : RedFree r) (blue : BlueFree r) (bad : ¬Conclusion r) :",
    "    ∃ a b c : Fin 139, a≠b ∧ a≠c ∧ b≠c ∧",
    "      bit r a.val≠bit r (277-a.val) ∧ bit r b.val≠bit r (277-b.val) ∧ bit r c.val≠bit r (277-c.val) :=",
    "  original_three_mismatches seven r red blue bad","#print axioms canonical_three","end Green17Mirror280.Groups"]
(out / "RankThreeJoined.lean").write_text("\n".join(root)+"\n")
