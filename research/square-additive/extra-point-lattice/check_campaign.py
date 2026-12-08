"""Check an extra-point search and retain an independently verifiable campaign receipt."""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess

from extra_generators import root


def digest(data):
    return hashlib.sha256(data).hexdigest()


def summarize(work, seeds, q_bound):
    gen = json.loads((work/"generator-receipt.json").read_bytes())
    table = json.loads(seeds.read_bytes())
    assert digest(seeds.read_bytes()) == gen["source_sha256"]
    hits = {}
    for row in gen["extra_four_column_rows"]:
        key = row["seed"], Fraction(row["original_offset"])
        labels = tuple(sorted(map(Fraction, row["matching_original_labels"])))
        known = table[key[0]][2]
        cols = sorted(map(Fraction, known["original_five_labels"]))
        assert key[1] not in set(map(Fraction, known["original_four_offsets"]))
        assert labels == tuple(c for c in cols if root(c+key[1]) is not None)
        assert len(labels) == 4
        if key in hits:
            assert hits[key] == labels
        hits[key] = labels
    integers = [
        "vectors", "prime_survivors", "exact_infinity", "exact_known_row",
        "exact_other_rejected", "four_hits_after_sieve", "five_hits", "distinct_new_abscissas",
    ]
    sums = Counter()
    native_rows = iter((work/"generators.in").read_text().splitlines())
    charts = []
    extra = []
    for line in (work/f"exact-{q_bound}.log").read_text().splitlines():
        kind, *fields = line.split()
        if kind in {"full", "near"}:
            extra.append(line)
            continue
        assert kind == "chart"
        idx, *counts = map(int, fields)
        header = list(map(int, next(native_rows).split()))
        assert idx == len(charts) == header[0]
        point_count = header[-1]
        terms = [next(native_rows) for _ in range(point_count)]
        assert len(terms) == point_count
        g = point_count-4
        expected = g*(625+2*81) + g*(g-1)*81 + 4*comb(min(g,8),3)
        assert counts[0] == expected and counts[1] == sum(counts[2:7])
        sums.update(dict(zip(integers,counts,strict=True)))
        charts.append([idx,g,*counts])
    assert next(native_rows,None) is None
    assert len(charts) == gen["charts"] == 3*len(table)
    assert not gen["extra_five_column_rows"]
    return {
        "input":seeds.name, "input_sha256":gen["source_sha256"], "seed_count":len(table),
        "indices":"zero-based original source order; offsets refer to original_four_offsets",
        "max_reduced_anchor_denominator":q_bound, "distinct_triples":gen["distinct_triples"],
        "chart_count":gen["charts"], "generator_counts":gen["counts"],
        "direct_four_of_five": [
            {"seed":idx,"original_offset":str(value),"matching_original_labels":list(map(str,columns))}
            for (idx,value),columns in sorted(hits.items())
        ],
        "direct_four_seed_count":len({i for i,_ in hits}), "direct_five_of_five":gen["extra_five_column_rows"],
        "generator_input_sha256":gen["native_input_sha256"], "exact_totals":sums,
        "exact_group_hits":extra, "per_chart_columns":["chart","new_generators",*integers],
        "charts":charts,
        "raw_outputs":{
            "triple_hits_sha256":digest((work/f"triples-{q_bound}.log").read_bytes()),
            "exact_group_sha256":digest((work/f"exact-{q_bound}.log").read_bytes())
        }
    }


def control(work):
    rows = (work/"generators.in").read_text().splitlines()
    header = rows[0].split()
    assert int(header[-1]) >= 5
    gap = int(header[1])
    header[4:8] = ["0","1",str(gap),"1"]
    header[-1] = "5"
    fixture = work/"duplicate-label-control.in"
    fixture.write_text(" ".join(header)+"\n"+"\n".join(rows[1:6])+"\n")
    with fixture.open("rb") as inp:
        sieve = subprocess.run([str((work/"extra_point_sieve").resolve())],
            stdin=inp,capture_output=True,check=True).stdout
    exact = subprocess.run([str((work/"extra_point_exact").resolve()),str(fixture)],
        input=sieve,capture_output=True,check=True).stdout
    needle = list(map(int,rows[5].split()))
    expected = Fraction(needle[0]**2,needle[1]**2)
    found = {Fraction(s.split()[2]) for s in exact.decode().splitlines() if s.startswith("full ")}
    assert expected in found
    counts = list(map(int,exact.decode().splitlines()[-1].split()[2:]))
    assert counts[0] == 787 and counts[1] == 787 and counts[6] > 0
    return {"type":"two deliberately repeated target labels; exercises positive output only",
        "witness_x":str(expected),"distinct_full_abscissas":len(found),
        "counts":counts,"modular_stdout_sha256":digest(sieve),"exact_stdout_sha256":digest(exact)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds",type=Path)
    parser.add_argument("workspace",type=Path)
    parser.add_argument("--q",type=int,default=4096)
    args = parser.parse_args()
    report = summarize(args.workspace,args.seeds,args.q)
    report["positive_control"] = control(args.workspace)
    (args.workspace/"extra-point-campaign.json").write_text(json.dumps(report,separators=(",",":"))+"\n")
    print(report["exact_totals"],report["positive_control"]["distinct_full_abscissas"])
