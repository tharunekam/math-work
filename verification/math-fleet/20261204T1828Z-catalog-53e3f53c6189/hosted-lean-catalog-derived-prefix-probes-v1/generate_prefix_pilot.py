#!/usr/bin/env python3
"""Emit a bounded three-block incidence pilot and a complete interval plan.

No full-prefix Lean certificate is emitted or executed by this generator.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import tarfile

ARCHIVE_SHA = "aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612"
CNF_SHA = "7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839"
PREFIX_SHA = "8dbeff51751629c9336a7547a12834d595c3d2e1217b42197e5dac66b9c92fa2"
MIRROR_SHA = "a0f08557b62d7d6b2c1b923134703928c62365683f13be92ab87895fcbd5a142"
CANDIDATE_SHA = "86ed09a995f4aa3f32485e074da8326288dcfa586c9188d59395d64d97547b97"
PREFIX_ROWS = 53840
MAX_ROWS = 256
MAX_COVERS = 3
NS = "Packing35.CornerDerivedPrefixReview"
CORE = "Packing35.CatalogRupCore"

GENERIC = """import CornerClauseWitnessReview
import CatalogInput35

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerDerivedPrefixReview

def inputRow (i : Nat) : CNF.Clause Nat :=
  CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get i)

def rowCheck (i : Nat) : Bool :=
  CornerClauseWitnessReview.clauseCheck (inputRow i)

theorem scan_physical {F : Family} (packing : IsPacking 35 F)
    (start count : Nat)
    (accepted : CatalogRupCore.scan rowCheck start count = true)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v)
    (i : Nat) (lower : start ≤ i) (upper : i < start + count) :
    (inputRow i).eval b = true := by
  exact CornerClauseWitnessReview.clauseCheck_sound packing (inputRow i)
    (CatalogRupCore.scan_at accepted lower upper) b same

#print axioms scan_physical
end Packing35.CornerDerivedPrefixReview
"""

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def load_mirror(path):
    need(sha(path.read_bytes()) == MIRROR_SHA, "candidate replay mirror hash")
    spec = importlib.util.spec_from_file_location("pinned_clause_mirror", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def probe_source(block):
    start,count,end = block["start"],block["count"],block["end_exclusive"]
    checked = "checked_%05d" % start
    physical = "physical_%05d" % start
    return f"""import CornerDerivedPrefixReview

/-! One bounded portion of the exact original prefix. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
namespace {NS}

theorem {checked} :
    CatalogRupCore.scan rowCheck {start} {count} = true := by
  decide +kernel

theorem {physical} {{F : Family}} (packing : IsPacking 35 F)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v)
    (i : Nat) (lower : {start} ≤ i) (upper : i < {end}) :
    (inputRow i).eval b = true := by
  exact scan_physical packing {start} {count} {checked} b same i lower upper

#print axioms {checked}
#print axioms {physical}
end {NS}
"""

def build(archive_path, mirror):
    archive = archive_path.read_bytes()
    need(len(archive) == 3914109 and sha(archive) == ARCHIVE_SHA, "archive identity")
    with tarfile.open(archive_path, "r:gz") as tf:
        member = tf.getmember("catalog-proof.cnf")
        need(member.isfile() and member.size == 722828, "CNF member metadata")
        cnf = tf.extractfile(member).read()
    need(sha(cnf) == CNF_SHA, "CNF member hash")
    lines = cnf.splitlines(keepends=True)
    need(len(lines) == 56520 and lines[0] == b"p cnf 2308 56519\n", "CNF shape")
    prefix = b"".join(lines[1:PREFIX_ROWS+1])
    need(len(prefix) == 673890 and sha(prefix) == PREFIX_SHA, "exact prefix hash")
    rows = []
    for line in lines[1:PREFIX_ROWS+1]:
        literals = tuple(map(int,line.split()))
        need(literals[-1] == 0 and all(0 < abs(x) <= 1441 for x in literals[:-1]), "prefix literal range")
        rows.append(literals[:-1])
    nw = {(r,c) for r in range(17) for c in range(17)}
    slots = [(r,c,a,b) for r in range(33) for c in range(33) for a in range(2) for b in range(2) if not mirror.cells((r,c,a,b)).isdisjoint(nw)]
    need(len(slots) == 1152 and [mirror.decode_slot(k) for k in range(1152)] == slots, "original catalog decoder binding")
    shapes = [mirror.cells(t) for t in slots]
    info = []
    outside_pairs = set()
    for index,row in enumerate(rows):
        word = mirror.witness_word([(abs(x),x>0) for x in row])
        tag,a,b,primitive = mirror.fast_primitive(word,shapes)
        need(primitive == row and 0 <= word < 16777216, "exact derived primitive row " + str(index+1))
        exterior_only = tag == 1 and (shapes[a] & shapes[b]).isdisjoint(nw)
        if exterior_only:
            outside_pairs.add((a,b))
        info.append({"index":index,"tag":tag,"cover_literals":len(row) if tag == 0 else 0,"exterior_only":exterior_only})
    need(len(outside_pairs) == 1044, "exterior-only pair preservation")
    blocks = []
    start = 0
    while start < PREFIX_ROWS:
        end,covers = start,0
        while end < PREFIX_ROWS and end-start < MAX_ROWS:
            if info[end]["tag"] == 0 and covers == MAX_COVERS:
                break
            covers += info[end]["tag"] == 0
            end += 1
        counts = Counter(x["tag"] for x in info[start:end])
        blocks.append({"number":len(blocks),"start":start,"count":end-start,"end_exclusive":end,"covers":counts[0],"conflicts":counts[1],"tile_holes":counts[2],"max_cover_literals":max(x["cover_literals"] for x in info[start:end]),"exterior_only_conflicts":sum(x["exterior_only"] for x in info[start:end]),"cover_rows":[x["index"]+1 for x in info[start:end] if x["tag"] == 0],"certificate_name":NS+".checked_%05d"%start})
        start = end
    cursor = 0
    for block in blocks:
        need(block["start"] == cursor and 0 < block["count"] <= MAX_ROWS and block["covers"] <= MAX_COVERS, "gap-free bounded partition")
        need(block["end_exclusive"] == block["start"] + block["count"], "interval endpoint")
        cursor = block["end_exclusive"]
    need(cursor == PREFIX_ROWS and len(blocks) == 215, "complete partition")
    prior_cover_rows = {1,8,24,23485}
    selected = {}
    selected["cover_dense"] = next(b for b in blocks if b["covers"] == 3 and prior_cover_rows.isdisjoint(b["cover_rows"]))
    selected["interior"] = max((b for b in blocks if b["count"] == 256 and b["max_cover_literals"] == 21 and b["covers"] > 0 and b["number"] != selected["cover_dense"]["number"]), key=lambda b:(b["covers"],-abs(b["start"]-25000)))
    selected["exterior"] = max((b for b in blocks if b["covers"] == 0 and b["tile_holes"] == 0), key=lambda b:(b["exterior_only_conflicts"],b["count"]))
    need([(b["start"],b["count"]) for b in selected.values()] == [(60,111),(28848,256),(53424,256)], "frozen representative blocks")
    names = {"cover_dense":"CornerDerivedPrefixCoverProbeReview","interior":"CornerDerivedPrefixInteriorProbeReview","exterior":"CornerDerivedPrefixExteriorProbeReview"}
    for label,block in selected.items():
        block["pilot_module"] = names[label]
    totals = {key:sum(b[key] for b in blocks) for key in ("count","covers","conflicts","tile_holes","exterior_only_conflicts")}
    need(totals == {"count":53840,"covers":289,"conflicts":48431,"tile_holes":5120,"exterior_only_conflicts":1400}, "full prefix inventory")
    plan = {"kind":"complete_incidence_prefix_interval_plan","version":1,"archive_sha256":ARCHIVE_SHA,"cnf_sha256":CNF_SHA,"prefix_sha256":PREFIX_SHA,"prefix_rows":PREFIX_ROWS,"max_rows_per_block":MAX_ROWS,"max_covers_per_block":MAX_COVERS,"block_count":len(blocks),"gap_free_complete_coverage":True,"totals":totals,"exterior_only_distinct_pairs":len(outside_pairs),"cover_count_distribution":dict(sorted(Counter(b["covers"] for b in blocks).items())),"selected_pilots":selected,"selected_pilot_rows":sum(b["count"] for b in selected.values()),"blocks":blocks,"selected_pilots_kernel_checked":False,"full_prefix_kernel_checked":False,"full_scan_execution_enabled":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
    return plan

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive",type=Path,required=True)
    parser.add_argument("--mirror",type=Path,required=True)
    parser.add_argument("--candidate-source",type=Path,required=True)
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    need(sha(args.candidate_source.read_bytes()) == CANDIDATE_SHA, "Lean candidate hash")
    plan = build(args.archive,load_mirror(args.mirror))
    args.output.mkdir(parents=True,exist_ok=False)
    files = {}
    reports = [NS+".scan_physical"]
    def write(name, source):
        data = source.encode()
        (args.output/(name+".lean")).write_bytes(data)
        files[name] = {"bytes":len(data),"sha256":sha(data)}
    write("CornerDerivedPrefixReview",GENERIC)
    for block in plan["selected_pilots"].values():
        write(block["pilot_module"],probe_source(block))
        reports.extend([NS+".checked_%05d"%block["start"],NS+".physical_%05d"%block["start"]])
    encoded = (json.dumps(plan,indent=2)+"\n").encode()
    (args.output/"prefix-interval-plan.json").write_bytes(encoded)
    generation = {"kind":"bounded_clause_derived_prefix_pilot_generation","files":files,"required_reports":reports,"interval_plan_bytes":len(encoded),"interval_plan_sha256":sha(encoded),"complete_plan_blocks":215,"complete_plan_rows":53840,"pilot_rows":623,"archive_replay_passed":True,"source_candidate_sha256":CANDIDATE_SHA,"python_mirror_sha256":MIRROR_SHA,"kernel_checked":False,"full_scan_execution_enabled":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
    (args.output/"GENERATION.json").write_text(json.dumps(generation,indent=2)+"\n")
    print(json.dumps(generation,indent=2))
if __name__ == "__main__":
    main()
