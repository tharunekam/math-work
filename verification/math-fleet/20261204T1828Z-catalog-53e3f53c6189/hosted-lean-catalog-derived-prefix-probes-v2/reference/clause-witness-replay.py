#!/usr/bin/env python3
"""Replay the proposed clause-derived witness over the exact saved prefix.

This is an independently executed Python mirror, not a Lean kernel certificate.
The Lean candidate uses fastCheck_sound as its semantic acceptance gate.
"""
from __future__ import annotations
import argparse
import ast
from collections import Counter
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import tarfile
import time

ROOT = Path(__file__).resolve().parent
ARCHIVE_SHA = "aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612"
CNF_SHA = "7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839"
PREFIX_SHA = "8dbeff51751629c9336a7547a12834d595c3d2e1217b42197e5dac66b9c92fa2"
BASELINE_SHA = "07db2000ea9bf530b02aaa80ee61ed85198159e1efa192a43f0955071ebe3a45"
POLICY_SHA = "385443399cbe1797f0884d6ea256a292ed74b87dbdb464502a0ee3451df04bde"
SOURCE_SHA = "86ed09a995f4aa3f32485e074da8326288dcfa586c9188d59395d64d97547b97"
SOURCE_BLOB = "843a953a4e00dea86ae0a73ab7961e169fbde259"
PREFIX_ROWS = 53840
LOW_MODULUS = 16777216

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def module_at(name, path, expected_sha):
    data = path.read_bytes()
    need(sha(data) == expected_sha, name + " source SHA256")
    ast.parse(data, filename=str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def witness_word(saved):
    # Mirror of witnessWord on a list of (variable, polarity) pairs.
    if len(saved) == 2 and saved[0][1] is False and saved[1][1] is False:
        u,v = saved[0][0],saved[1][0]
        if 0 < u <= 1152:
            if 0 < v <= 1152:
                return 1 + 4*(u-1) + 8192*(v-1)
            if 1153 <= v <= 1441:
                return 2 + 4*(u-1) + 8192*(v-1153)
        return 3
    if saved:
        h,positive = saved[-1]
        if positive is True and 1153 <= h <= 1441:
            return 4*(h-1153)
    return 3

def decode_slot(k):
    if k < 1020:
        return k//68,(k%68)//4,(k%4)//2,k%2
    row,u = 15+(k-1020)//66,(k-1020)%66
    if u < 60:
        return row,u//4,(u%4)//2,u%2
    return row,15+(u-60)//3,((u-60)%3)//2,((u-60)%3)%2

def cells(slot):
    r,c,a,b = slot
    return {(r+2*a,c+j) for j in range(3)} | {(r+i,c+2*b) for i in range(3)}

def fast_primitive(word, shapes):
    tag,a,b = word%4,(word//4)%2048,(word//8192)%2048
    if tag == 0:
        need(a < 289, "cover Fin289 bound")
        point = a//17,a%17
        return tag,a,b,tuple([i+1 for i,shape in enumerate(shapes) if point in shape]+[1153+a])
    if tag == 1:
        need(a < 1152 and b < 1152, "conflict catalog bounds")
        need(a != b and bool(shapes[a] & shapes[b]), "complete-footprint conflict validity")
        return tag,a,b,(-(a+1),-(b+1))
    if tag == 2:
        need(a < 1152 and b < 289, "tile-hole bounds")
        need((b//17,b%17) in shapes[a], "tile-hole footprint membership")
        return tag,a,b,(-(a+1),-(1153+b))
    raise ValueError("invalid fallback reached on a prefix row")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--source", type=Path, default=ROOT/"CornerClauseWitnessReview.lean")
    parser.add_argument("--baseline-generator", type=Path, default=ROOT/"reference/generate_prefix_witnesses.py")
    parser.add_argument("--policy-driver", type=Path, default=ROOT/"reference/policy-driver.py")
    parser.add_argument("--receipt", type=Path, default=ROOT/"replay-receipt.json")
    args = parser.parse_args()
    started = time.monotonic()
    source = args.source.read_bytes()
    need(len(source) == 1418 and sha(source) == SOURCE_SHA, "candidate source identity")
    need(hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest() == SOURCE_BLOB, "candidate Git blob")
    policy = module_at("clause_witness_policy", args.policy_driver, POLICY_SHA)
    source_policy = policy.source_policy(args.source)
    need(source_policy["declared_theorems"] == ["Packing35.CornerClauseWitnessReview.clauseCheck_sound"], "one soundness report")
    imports = re.findall(r"^import\s+(\S+)\s*$", policy.lean_code(source.decode()), re.M)
    need(imports == ["CornerFastIncidenceReview"], "minimal import inventory")
    need(re.findall(r"^#print axioms\s+(\S+)\s*$", policy.lean_code(source.decode()), re.M) == ["clauseCheck_sound"], "named axiom report")
    baseline = module_at("clause_witness_baseline", args.baseline_generator, BASELINE_SHA)
    archive = args.archive.read_bytes()
    need(len(archive) == 3914109 and sha(archive) == ARCHIVE_SHA, "archive identity")
    with tarfile.open(args.archive, "r:gz") as tf:
        member = tf.getmember("catalog-proof.cnf")
        need(member.isfile() and member.size == 722828, "CNF member metadata")
        cnf = tf.extractfile(member).read()
    need(sha(cnf) == CNF_SHA, "CNF SHA256")
    lines = cnf.splitlines(keepends=True)
    need(len(lines) == 56520 and lines[0] == b"p cnf 2308 56519\n", "original input shape")
    prefix = b"".join(lines[1:PREFIX_ROWS+1])
    need(len(prefix) == 673890 and sha(prefix) == PREFIX_SHA, "original prefix identity")
    rows = []
    for line in lines[1:PREFIX_ROWS+1]:
        parsed = tuple(map(int,line.split()))
        need(parsed[-1] == 0 and all(0 < abs(x) <= 1441 for x in parsed[:-1]), "prefix numeric literal bounds")
        rows.append(parsed[:-1])
    reference_rows,reference_words,reference_bytes,reference_counts = baseline.build()
    need(rows == reference_rows and prefix == reference_bytes, "archived prefix equals pinned reference")
    nw = {(r,c) for r in range(17) for c in range(17)}
    slots = [(r,c,a,b) for r in range(33) for c in range(33) for a in range(2) for b in range(2) if not cells((r,c,a,b)).isdisjoint(nw)]
    need(len(slots) == 1152 and [decode_slot(i) for i in range(1152)] == slots, "arithmetic decoder equals original catalog order")
    shapes = [cells(decode_slot(i)) for i in range(1152)]
    need(len(set(map(frozenset,shapes))) == 1152 and all(len(s) == 5 for s in shapes), "unique full five-cell shapes")
    counts = Counter()
    original_cell_counts = Counter()
    exterior_only_pairs = set()
    exterior_only_rows = []
    words = []
    for index,(row,reference_word) in enumerate(zip(rows,reference_words)):
        saved = [(abs(x),x>0) for x in row]
        word = witness_word(saved)
        need(0 <= word < LOW_MODULUS and word == reference_word % LOW_MODULUS, "derived low fields at row "+str(index+1))
        tag,a,b,primitive = fast_primitive(word,shapes)
        need(set(primitive) <= set(row), "signed primitive inclusion at row "+str(index+1))
        need(primitive == row, "exact ordered clause equality at row "+str(index+1))
        words.append(word)
        counts[("cover","conflict","tile_hole")[tag]] += 1
        cell_number = reference_word // LOW_MODULUS
        cell = cell_number//19,cell_number%19
        if tag == 1:
            original_cell_counts["interior_conflict" if cell in nw else "exterior_conflict"] += 1
            if (shapes[a] & shapes[b]).isdisjoint(nw):
                exterior_only_pairs.add((a,b))
                exterior_only_rows.append(index+1)
    need(dict(counts) == {"cover":289,"conflict":48431,"tile_hole":5120}, "all prefix primitive counts")
    need(dict(original_cell_counts) == {"interior_conflict":45614,"exterior_conflict":2817}, "original conflict occurrence counts")
    need(len(exterior_only_pairs) == 1044, "exterior-only pair preservation")
    need([i+1 for i,row in enumerate(rows) if row == (-62,-64)] == [583,1822,5135], "discriminating exterior-only rows")
    word_bytes = "".join(str(w)+"\n" for w in words).encode()
    receipt = {
        "kind":"clause_derived_witness_exact_prefix_replay",
        "created_utc":datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds":time.monotonic()-started,
        "source":{"path":args.source.name,"bytes":len(source),"sha256":SOURCE_SHA,"git_blob":SOURCE_BLOB},
        "archive":{"bytes":len(archive),"sha256":ARCHIVE_SHA,"cnf_bytes":len(cnf),"cnf_sha256":CNF_SHA,"prefix_bytes":len(prefix),"prefix_sha256":PREFIX_SHA,"prefix_rows":PREFIX_ROWS},
        "pinned_reference_generator_sha256":BASELINE_SHA,
        "pinned_source_policy_driver_sha256":POLICY_SHA,
        "all_replay_checks_passed":True,
        "all_53840_actual_rows_checked":True,
        "derived_words_match_original_low_fields":True,
        "all_word_and_primitive_bounds_passed":True,
        "all_full_footprint_validity_checks_passed":True,
        "all_signed_literal_inclusions_passed":True,
        "all_ordered_clause_equalities_passed":True,
        "arithmetic_decoder_equals_all_1152_original_slots":True,
        "invalid_fallback_rows":0,
        "primitive_counts":dict(counts),
        "original_conflict_occurrences":dict(original_cell_counts),
        "exterior_only_distinct_pairs":len(exterior_only_pairs),
        "exterior_only_row_occurrences":len(exterior_only_rows),
        "exterior_only_rows_sha256":sha("".join(str(i)+"\n" for i in exterior_only_rows).encode()),
        "derived_word_sequence_bytes":len(word_bytes),
        "derived_word_sequence_sha256":sha(word_bytes),
        "source_policy":source_policy,
        "imports":imports,
        "new_theorem_count":1,
        "external_lean_witness_table_required":False,
        "semantic_gate":"CornerFastIncidenceReview.fastCheck_sound",
        "kernel_checked":False,
        "new_lean_module_compiled":False,
        "full_kernel_scan_launched":False,
        "hosted_job_started":False,
        "official_checked":False,
        "full_root_accepted":False,
        "publication_ready":False,
        "scope":"Executed Python mirror and source-policy preflight for the exact original prefix. This is not a Lean proof or an official target verdict."
    }
    args.receipt.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))

if __name__ == "__main__":
    main()
