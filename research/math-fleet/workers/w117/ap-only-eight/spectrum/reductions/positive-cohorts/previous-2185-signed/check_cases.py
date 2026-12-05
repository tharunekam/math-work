"""Produce, independently replay and checkpoint the original AP alternatives of the four previously bounded arms of historical guard 2185."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_rup(rows, row, hints):
    fixed = {-x for x in row}
    for offset, h in enumerate(hints):
        clause = rows[h-1]
        assert h > 0 and not any(x in fixed for x in clause)
        live = [x for x in clause if -x not in fixed]
        if not live:
            assert offset == len(hints)-1
            return
        assert len(live) == 1
        fixed.add(live[0])
    raise ValueError("no final conflict")


def original_rows():
    triples = [[-a, -(a+d), -(a+2*d)] for d in range(1, 139) for a in range(1,279-2*d)]
    progressions = [[a+k*d for k in range(17)] for d in range(1,18) for a in range(1,279-16*d)]
    endpoints = [[-(279-2*d), -(279-d)] for d in range(1,140)]
    return triples + progressions + endpoints + [[-278], [-277], list(range(262,277))]


def main():
    packet, roster_path, scratch = (Path(p).resolve() for p in sys.argv[1:4])
    shard, nshards, cap = map(int, sys.argv[4:7])
    scratch.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(packet.parent))
    sys.path.insert(0, str(packet.parents[1]/"lean"/"exact87"))
    from verify_ordinal import source_verifier
    from github_checkpoint import publish
    specification = json.loads((packet/"cases.json").read_bytes())
    roster_bytes = roster_path.read_bytes()
    assert digest(roster_bytes) == specification["roster_sha256"]
    roster = json.loads(roster_bytes)
    previous = json.loads((packet.parents[1]/"global-exact-1809.json").read_bytes())
    assert len(set(previous["ids"])) == previous["count"] == 1809
    rows = original_rows()
    formula = scratch/"original.cnf"
    formula.write_text("p cnf 278 21602\n" + "".join(" ".join(map(str,r)) + " 0\n" for r in rows))
    assert digest(formula.read_bytes()) == specification["original_sha256"]
    verify_ordinal = source_verifier(formula)
    prog = scratch/"hit-original"
    subprocess.run(["cc","-std=c11","-O2","-mpopcnt","-Wall","-Wextra",str(packet.parent/"hit_original.c"),"-o",str(prog)],check=True)
    original_case = specification["canonical_id"]
    first = specification["first"]
    assert original_case == 2185 and roster[original_case] == first["seed"]
    assert original_case not in previous["ids"]
    for j, child in enumerate(first["children"]):
        assert child == first["seed"] + [-x for x in first["order"][:j]] + [first["order"][j]]
    first_pool = rows + [[-x for x in child] for child in first["children"]]
    check_rup(first_pool, first["end"]["row"], first["end"]["hints"])
    selection = set(specification["hosted_ids"][shard::nshards])
    final = []
    for plan in specification["plans"]:
        case = plan["id"]
        if case not in selection:
            continue
        assert roster[original_case] == plan["original"]
        assert plan["parent"] == first["children"][first["order"].index(case)]
        for j, child in enumerate(plan["children"]):
            ordered = plan["ordered_choices"]
            assert child["seed"] == plan["parent"] + [-x for x in ordered[:j]] + [ordered[j]]
        pool = list(rows)
        for reason in plan["previous_source_units"] + plan["child_rules"]:
            check_rup(pool, reason["row"], reason["hints"])
            pool.append(reason["row"])
        support = []
        with io.BytesIO() as buffer:
            with zipfile.ZipFile(buffer, "w", zipfile.ZIP_DEFLATED, compresslevel=5) as z:
                for child in plan["children"]:
                    if child["mode"] != "native":
                        continue
                    x = child["choice"]
                    raw = scratch/(str(case)+"-"+str(x)+".u16")
                    args = [str(prog),str(formula),str(raw),str(cap),*map(str,child["seed"])]
                    run = subprocess.run(args, capture_output=True, text=True)
                    assert run.returncode in (0,10,20), run.stderr
                    stat = {"choice":x,"guard":child["seed"],"exit":run.returncode,"native_stdout":run.stdout}
                    if run.returncode == 20:
                        data = raw.read_bytes()
                        rec = verify_ordinal(data,child["seed"])
                        assert len(data) == 2*rec["nodes"]
                        stat.update(checked=rec,ordinal_sha256=digest(data))
                        z.writestr(str(x)+".u16",data)
                    if run.returncode == 10:
                        model = set(map(int, run.stdout.splitlines()[1].split()))
                        assert all((abs(y) in model)==(y>0) for y in child["seed"])
                        assert all(any((abs(y) in model)==(y>0) for y in clause) for clause in rows)
                        stat["original_model"] = sorted(model)
                    support.append(stat)
                    raw.unlink(missing_ok=True)
                    print(case,x,stat,flush=True)
            packed = buffer.getvalue()
        complete = all(s["exit"] == 20 for s in support)
        if complete:
            pool += [[-v for v in s["guard"]] for s in support]
            r = plan["conditional_composition"]
            check_rup(pool, r["row"], r["hints"])
            assert set(-v for v in r["row"]) <= set(plan["parent"])
        summary = {"case":original_case,"parent_choice":case,"parent_guard":plan["parent"],"original":roster[original_case],"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"shard":shard,"child_evidence":support,"all_original_children_verified":complete,"parent":plan["conditional_composition"] if complete else None,"archive_sha256":digest(packed),"whole_H4_proved":False}
        artifact = (json.dumps(summary,indent=2)+"\n").encode()
        if any(s["exit"] in (10,20) for s in support):
            prefix = "research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/previous-2185-signed"
            pin = publish(prefix,"checked/"+str(case),{"original.json":artifact,"ordinals.zip":packed},"W117 checkpoint historical 2185 under original red option "+str(case)+" with "+str(sum(s["exit"]==20 for s in support))+" independently replayed AP children")
            print("checkpoint",case,pin,flush=True)
        (scratch/(str(case)+".json")).write_bytes(artifact)
        final.append(summary)
    (scratch/"summary.json").write_text(json.dumps(final,indent=2)+"\n")


if __name__ == "__main__":
    main()
