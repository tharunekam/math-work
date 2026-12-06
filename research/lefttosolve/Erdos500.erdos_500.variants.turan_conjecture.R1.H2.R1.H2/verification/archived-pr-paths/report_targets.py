"""Report frozen proof and immediate-reduction hits after both source-bound replays."""
import importlib.util
import json
import re
import sys
import zipfile
from collections import Counter
from pathlib import Path

def check(ok, text):
    if not ok:
        raise ValueError(text)

def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

def read(path):
    return json.loads(path.read_bytes())

def dump(path, obj):
    with path.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(obj, f, ensure_ascii=True, sort_keys=True)
        f.write("\n")

def emit(artifact, native, usable, unresolved, quarantine, hits):
    check(native == usable + len(quarantine), "incorrect exclusion arithmetic")
    check(native + unresolved == 45457, "incorrect frozen partition")
    summary = {"artifact":artifact, "frozen":45457, "native_reported":native,
               "projected":usable, "unresolved":unresolved,
               "excluded_unequal_tree_empty":len(quarantine), "unexamined":unresolved+len(quarantine),
               "hit_versions":len(hits), "hit_paths":sum(len(h["matches"]) for h in hits)}
    print("W390_PROJECTION_V1 " + json.dumps(summary, separators=(",",":")), flush=True)
    for h in hits[:20]:
        row={"artifact":artifact, "pr":h["pr"], "base":h["base"], "head":h["head"],
             "state_at_observation":h["state_at_observation"], "base_ref":h["base_ref"], "matches":h["matches"]}
        print("W390_TARGET_HIT_V1 " + json.dumps(row, ensure_ascii=True, separators=(",",":")), flush=True)
    return summary

def main(source, result_zip, out, registry_path):
    first = module("immutable_first_projection", source / "project_first_targets.py")
    validator = module("immutable_second_validator", source / "verify_second_continuation.py")
    first_projection = read(out / "first-target-paths.json")
    r1 = read(out / "first-replay.json")
    r2 = read(out / "second-replay.json")
    check((r1["artifact"], r1["verified"], r1["unresolved"], r1["new_native_certificates"]) ==
          (15968810616, 12022, 33435, 5909) and r1["empty_different_root_trees_for_separate_native_replay"] == [],
          "wrong first replay or an unresolved empty-tree certificate")
    check((first_projection["artifact"], first_projection["covered"], first_projection["unresolved"]) ==
          (15968810616, 12022, 33435), "wrong first projection")
    one = emit(15968810616,12022,12022,33435,[],first_projection["hits"])
    check((r2["artifact"], r2["verified"], r2["unresolved"], r2["new_native_certificates"]) ==
          (15982595636,15805,29652,3783), "wrong second replay")
    excluded = r2["empty_different_root_trees_for_separate_native_replay"]
    check(isinstance(excluded,list) and all(type(x) is int and x>0 for x in excluded) and
          len(set(excluded))==len(excluded), "invalid empty exception identifiers")
    with zipfile.ZipFile(result_zip) as z:
        summary,roster,paths,unresolved = validator.census(z,validator.RUN,validator.HEAD)
    check(summary["sha256"]==validator.TERMINAL_HASHES and len(paths)==15805 and len(unresolved)==29652,
          "second row identities or partition changed")
    registry = read(registry_path)
    ids = [r["id"] for r in registry["rows"]]
    check(registry["counts"]["forms"]==len(ids)==len(set(ids))==64,"incorrect funded registry")
    groups = {r["id"]:r["prize_group"] for r in registry["rows"]}
    check(registry["counts"]["prize_groups"]==len(set(groups.values()))==56,"incorrect funded sponsor groups")
    funded_ids = set(ids)
    funded_proofs = {"proofs/" + i + ".lean":i for i in ids}
    direct = re.compile(r"reductions/(.+)\.R[0-9]+\.lean")
    funded_hits = []
    funded_counts = {i:{"exact_proofs":0,"immediate_reductions":0} for i in ids}
    def funded(path):
        if path in funded_proofs:
            return funded_proofs[path],"exact_proofs"
        if path.startswith("reductions/"):
            match = direct.fullmatch(path)
            if match and match.group(1) in funded_ids:
                return match.group(1),"immediate_reductions"
        return None
    unknown = set(excluded)
    found = set()
    hits = []
    bases = Counter()
    for k, names in sorted(paths.items()):
        row = roster[k[0]][1]
        check(row["state"]=="OPEN","non-open historical bound row")
        if k[0] in unknown:
            check(not names,"an exception belongs to a nonempty vector")
            found.add(k[0])
            continue
        bases[row["baseRefName"]] += 1
        matches = [(kind[0],kind[1],p) for p in sorted(names) if (kind:=first.matched(p))]
        fs = [(v[0],v[1],p) for p in sorted(names) if (v:=funded(p))]
        if fs:
            for ident,kind,_ in fs:
                funded_counts[ident][kind]+=1
            funded_hits.append({"pr":k[0],"base":k[1],"head":k[2],"state_at_observation":row["state"],
                                "base_ref":row["baseRefName"],"observed_updated":row["updatedAt"],"matches":fs})
        if matches:
            hits.append({"pr":k[0],"base":k[1],"head":k[2],"state_at_observation":row["state"],
                         "base_ref":row["baseRefName"],"observed_updated":row["updatedAt"],
                         "title":row["title"],"matches":matches})
    check(found==unknown,"exception not in actual second archive")
    two = emit(15982595636,15805,sum(bases.values()),29652,excluded,hits)
    second = {"artifact_sha256":validator.RESULT_DIGEST, "member_sha256":summary["sha256"],
              "observed_utc":first_projection["observed_utc"], "base_refs":dict(bases),
              "hits":hits,"quarantined_prs":excluded,**two}
    dump(out/"second-target-paths.json",second)
    funded_summary={"artifact":15982595636,"registry_git_blob":"c57038b06a254b5ea0e444d9253852c93d97b44e",
                    "forms":len(ids),"prize_groups":len(set(groups.values())),"forms_with_a_match":sum(any(cs.values()) for cs in funded_counts.values()),
                    "hit_pr_versions":len(funded_hits),"exact_proof_path_observations":sum(cs["exact_proofs"] for cs in funded_counts.values()),
                    "immediate_reduction_path_observations":sum(cs["immediate_reductions"] for cs in funded_counts.values()),
                    "projected":two["projected"],"unexamined":two["unexamined"]}
    dump(out/"second-funded-paths.json",{**funded_summary,"by_form":{i:{"prize_group":groups[i],**cs} for i,cs in funded_counts.items()},"hits":funded_hits,
         "observed_utc":first_projection["observed_utc"],"quarantined_prs":excluded,
         "scope":"Exact path observations on the frozen PR versions; no certification of mathematical correctness or live status."})
    print("W390_FUNDED_V1 " + json.dumps(funded_summary,separators=(",",":")),flush=True)
    targets = {"exact_proofs":sorted(first.EXACT), "immediate_numbered_reduction_roots":list(first.ROOTS)}
    dump(out/"projection-summary.json",{"status":"VERIFIED_FROZEN_PROJECTIONS","targets":targets,
         "first":one,"second":two,"scope":"Historical immutable versions only. Unexamined versions and later changes remain open."})

if __name__=="__main__":
    if len(sys.argv)!=5:
        raise SystemExit("usage: report_targets.py HELPER_DIR SECOND_ZIP EVIDENCE_DIR FUNDED_REGISTRY")
    main(*(Path(s).resolve() for s in sys.argv[1:]))
