"""Count exact repeated zero-state data in the archived prime-47 certificate."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import sqlite3
from pathlib import Path


def summarize(source, database):
    con = sqlite3.connect(database)
    con.execute("pragma temp_store=file")
    con.execute("pragma cache_size=-6000")
    con.execute("create table records (level integer, lower text, scale integer, factors text, priced integer, cutoff text, horizon text, witness_scale text, price text)")
    digest = hashlib.sha256()
    counters = Counter()
    def rows():
        with gzip.open(source, "rb") as f:
            for raw in f:
                digest.update(raw)
                obj = json.loads(raw)
                st, wt = obj["state"], obj["witness"]
                counters["all"] += 1
                if st["c"] != 0:
                    continue
                x = [int(k) for k in st["X"]]
                d = int(st["D"])
                if not x == sorted(set(x)) or d <= 0 or d & (d-1) or int(st["b"]) != x[-1]:
                    raise ValueError("unexpected state invariant")
                priced = not wt.get("terminal", False)
                counters["priced" if priced else "terminal"] += 1
                yield (st["level"], str(st["b"]), d.bit_length()-1, ",".join(map(str,x)), int(priced),
                       str(wt.get("z","")), str(wt.get("H","")), str(wt.get("scale","")),
                       ",".join(str(i) for i in wt.get("costs", [])))
    con.executemany("insert into records values (?,?,?,?,?,?,?,?,?)", rows())
    con.commit()
    rec = {"raw_sha256":digest.hexdigest(), "all_rows":counters["all"],"zero_priced":counters["priced"],
           "zero_terminal":counters["terminal"],"group_counts":{}}
    assert rec["raw_sha256"] == "b97e8d51f015e0daa779052ce8da2983ed2a395dd4253a474a0b43cdf6b56f7c"
    queries = {
        "zero_full_state": ("", "factors,scale,level"),
        "zero_state_without_level": ("", "factors,scale"),
        "zero_factor_sets": ("", "factors"),
        "priced_without_level": ("where priced=1", "factors,scale"),
        "priced_identical_node_checks": ("where priced=1", "factors,scale,cutoff,horizon,witness_scale,price"),
        "priced_identical_successor_queries_without_scale": ("where priced=1","factors,cutoff"),
        "priced_identical_local_charge_data": ("where priced=1", "factors,cutoff,horizon,witness_scale,price"),
        "terminal_same_factor_set": ("where priced=0","factors")
    }
    for name,(filter_by,keys) in queries.items():
        q = f"select count(*),sum(n),sum(n-1),max(n) from (select count(*) as n from records {filter_by} group by {keys})"
        groups,total,saved,maximum = con.execute(q).fetchone()
        rec["group_counts"][name] = {"groups":groups,"rows":total,"equal_after_first":saved,"max_group_size":maximum}
    con.close()
    return rec


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("database",type=Path)
    parser.add_argument("result",type=Path)
    a=parser.parse_args()
    a.result.write_text(json.dumps(summarize(a.source,a.database),indent=2)+"\n")
