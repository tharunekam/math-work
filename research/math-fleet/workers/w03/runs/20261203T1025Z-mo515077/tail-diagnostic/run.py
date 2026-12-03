#!/usr/bin/env python3
"""Rebuild the four bounded tail diagnostics in a new output directory."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import tempfile
import time

BASE = Path(__file__).resolve().parent
QUOTIENT = BASE.parent / "quotient"
CROSSCHECK_SHA = "5ea4edc2c21026c24e9e17df3ea94e2d8c6ad25aa736d97d5e906d6d9ee71dca"
INDEX_SOURCE_SHA = "67a8df0ceab927d3309153091cc0d15d6b0eca8805d00b7b692bead935229240"
VECTOR_KEYS = ("quotient_layers", "translation_counts", "rotated_translation_counts", "layers")
CLASS_KEYS = ("multiplicity", "V", "E", "F", "beta", "tau", "J", "covered", "shared",
              "horizontal", "layer", "next_layer", "far", "b0", "b2", "bound")
ADDRESS_CAP = 512 * 1024**2

def now():
    return datetime.now(timezone.utc).isoformat()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (ADDRESS_CAP, ADDRESS_CAP))

def peak(ds):
    return [i for i, x in enumerate(ds) if x == max(ds)]

def validate(rows, raw, reference):
    q = reference["quotient_layers"]
    g = reference["layers"]
    assert len(raw) == sum(q) == reference["quotient_size"]
    assert Counter(raw) == {d:h for d,h in enumerate(q)}
    assert [r["h"] for r in rows] == q
    assert all(d == r["d"] and r["n"] == reference["n"] for d, r in enumerate(rows))
    assert len(g) >= len(q) and len(g) <= len(q)+1
    assert sum(g) == 2*len(raw)
    assert all(r["tail_vertices"] == sum(q[r["d"]:]) for r in rows)
    assert all(a["tau_max"] >= b["tau_max"] for a,b in zip(rows, rows[1:]))
    for r in rows:
        cs = [dict(zip(CLASS_KEYS, a, strict=True)) for a in r["component_classes"]]
        assert sum(a["multiplicity"] for a in cs) == r["components"]
        assert all(a["beta"] == a["E"]-a["V"]+1 and
                   a["tau"] == a["beta"]-a["F"] for a in cs)
        assert all(a["J"] <= a["horizontal"] and a["J"] <= a["covered"] for a in cs)
        assert sum(a["J"]*a["multiplicity"] for a in cs) == r["J"]
        assert sum(a["bound"]*a["multiplicity"] for a in cs) == r["Euler_bound_sum"]
    tau1 = next(r["d"] for r in rows[1:] if r["tau_max"] <= 1)
    tau0 = next(r["d"] for r in rows[1:] if r["tau_max"] == 0)
    first_agg = next(d for d in range(1,len(q)) if
                     all(r["Euler_bound_sum"]<=0 for r in rows[d:]))
    first_local = next(d for d in range(1,len(q)) if
                     all(r["positive_bounds"]==0 for r in rows[d:]))
    def interesting(r):
        return {k:r[k] for k in ("d","h","next_h","components","tau_max","J",
                                   "horizontal_s_pairs_at_d_plus_1","Euler_bound_sum",
                                   "positive_bounds","positive_local_deltas")}
    keep = set(peak(q) + peak(g) + [max(1,tau1-1),tau1,tau0,first_agg,first_local])
    obs = [interesting(r) for r in rows if r["d"] in keep]
    sign_changes = []
    for r in rows[1:]:
        if r["Euler_bound_sum"]>0 >= r["Euler_bound_sum"]-r["J"]:
            sign_changes.append(r["d"])
    return dict(n=reference["n"], quotient_size=len(raw), quotient_peak_indices=peak(q),
                full_peak_indices=peak(g), quotient_peak_height=max(q), full_peak_height=max(g),
                quotient_diameter=len(q)-1, full_diameter=len(g)-1, first_max_tau_le1=tau1,
                first_max_tau_zero=tau0, first_nonpositive_aggregate_bound_suffix=first_agg,
                first_all_nonpositive_component_bounds_suffix=first_local,
                J_changes_aggregate_bound_from_nonpositive_to_positive_at=sign_changes,
                selected_rows=obs)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    out = parser.parse_args().output.resolve()
    out.mkdir(exist_ok=False, parents=True)
    baseline = QUOTIENT / "crosscheck.jsonl"
    source = QUOTIENT / "quotient_layers.cpp"
    assert sha(baseline) == CROSSCHECK_SHA and sha(source) == INDEX_SOURCE_SHA
    assert source.read_bytes().split(b"// Three fixed-size bitmaps")[0] == (BASE/"quotient_index.hpp").read_bytes()
    refs = {r["n"]:r for r in map(json.loads,baseline.read_text().splitlines())}
    compile_args = ["g++","-std=c++17","-O3","-Wall","-Wextra","-Werror"]
    receipt = dict(started_utc=now(), address_cap_bytes=ADDRESS_CAP,
                   component_class_keys=list(CLASS_KEYS), reference_crosscheck_sha256=CROSSCHECK_SHA,
                   reviewed_quotient_source_sha256=INDEX_SOURCE_SHA, matched_vectors=list(VECTOR_KEYS),
                   code_sha256={f:sha(BASE/f) for f in ["run.py","quotient_index.hpp","tails.cpp"]},
                   compiler=subprocess.check_output(["g++","--version"],text=True).splitlines()[0],
                   compile_flags=compile_args[1:], cases=[], complete=False)
    write_json(out/"receipt.json",receipt)
    summaries = []
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        binary = Path(tmp)/"tails"
        subprocess.run(compile_args+["tails.cpp","-o",str(binary)],cwd=BASE,check=True)
        receipt["executable_sha256"] = sha(binary)
        for n in (5,40,193,194):
            reference = refs[n]
            payload = ''.join(str(len(reference[k]))+' '+' '.join(map(str,reference[k]))+'\n'
                              for k in VECTOR_KEYS)
            rawpath=Path(tmp)/"distances.bin"
            statpath=out/f"radii-{n}.jsonl"
            distpath=out/f"distances-{n}.bin.gz"
            begin = time.monotonic()
            when = now()
            with statpath.open("wb") as dest:
                result = subprocess.run([binary,str(n),rawpath],input=payload.encode(),stdout=dest,
                                        stderr=subprocess.PIPE,preexec_fn=limits,timeout=240)
            if result.stderr:
                (out/f"stderr-{n}.txt").write_bytes(result.stderr)
            result.check_returncode()
            raw = rawpath.read_bytes()
            with distpath.open("wb") as dest, gzip.GzipFile(filename="",mode="wb",fileobj=dest,
                                                            compresslevel=6,mtime=0) as compressed:
                compressed.write(raw)
            rows = [json.loads(x) for x in statpath.read_text().splitlines()]
            summaries.append(validate(rows,raw,reference))
            write_json(out/"summary.json",summaries)
            receipt["cases"].append(dict(n=n,started_utc=when,finished_utc=now(),
                  elapsed_seconds=round(time.monotonic()-begin,3),returncode=result.returncode,
                  raw_distance_bytes=len(raw),raw_distance_sha256=sha(rawpath),
                  compressed_distance_sha256=sha(distpath),per_radius_sha256=sha(statpath),
                  all_four_reference_vectors_match=True,raw_byte_table_histogram_matches=True))
            write_json(out/"receipt.json",receipt)
            print(n, "ok", "peak", peak(reference["quotient_layers"]), "tau<=1",
                  summaries[-1]["first_max_tau_le1"], "tau=0",summaries[-1]["first_max_tau_zero"],
                  flush=True)
    receipt.update(complete=True,finished_utc=now(),summary_sha256=sha(out/"summary.json"),
                   max_child_rss_kib_including_compiler=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    write_json(out/"receipt.json", receipt)

if __name__=="__main__":
    main()
