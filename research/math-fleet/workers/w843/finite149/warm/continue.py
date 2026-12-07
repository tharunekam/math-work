"""Complete missing 149-cutoff residue subtrees from previously checked integer leaves."""
from hashlib import sha256
import gzip
import importlib.util
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
FAMILY = HERE.parent
SPEC = importlib.util.spec_from_file_location("finite149_solver", FAMILY / "solve.py")
solver = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(solver)
PRIMES = solver.PRIMES


class CoverFound(Exception):
    def __init__(self, residues):
        self.residues = residues


def inspect(node, prefix):
    if node.get("type") == "weights":
        used = {}
        for site, weight in node["sites"]:
            if (type(site) is not int or type(weight) is not int or not 1 <= site <= 432
                    or not 0 < weight < 2**53 or site in used
                    or any(site % p == r for p, r in zip(PRIMES, prefix))):
                raise ValueError("invalid site weight")
            used[site] = weight
        mass = sum(used.values())
        capacity = 0
        for p in PRIMES[len(prefix):]:
            bins = [0] * p
            for site, weight in used.items():
                bins[site % p] += weight
            capacity += max(bins)
        if mass <= capacity:
            raise ValueError("weights failed the exact obstruction")
        return 1
    p = PRIMES[len(prefix)]
    if node["prime"] != p or len(node["children"]) != p:
        raise ValueError("incomplete prime split")
    return sum(inspect(child, (*prefix, r)) for r, child in enumerate(node["children"]))


def canonical(data):
    return json.dumps(data, separators=(",", ":")).encode() + b"\n"


def save_gz(path, data):
    raw = canonical(data)
    path.write_bytes(gzip.compress(raw, compresslevel=5, mtime=0))
    return {"sha256": sha256(raw).hexdigest(), "bytes": len(raw),
            "compressed_sha256": sha256(path.read_bytes()).hexdigest()}


def main():
    destination = Path(sys.argv[1]).resolve()
    destination.mkdir(parents=True, exist_ok=True)
    requested = list(map(int, sys.argv[2].split(",")))
    deadline = time.monotonic() + int(sys.argv[3])
    manifest = json.loads((HERE / "sources.json").read_bytes())
    labels = json.loads((FAMILY / "plan-eleven.json").read_bytes())["representatives"]
    results = {}
    for idx in requested:
        if time.monotonic() >= deadline:
            break
        label = labels[idx]
        record = next(row for row in manifest if row["index"] == idx)
        path = HERE / "frontier" / (label+".json")
        raw = path.read_bytes()
        if sha256(raw).hexdigest() != record["sha256"]:
            raise ValueError("frontier identity changed")
        seed = json.loads(raw)
        fixed = tuple([0, *map(int, label.split("-"))])
        if seed["index"] != idx or seed["profile"] != list(fixed):
            raise ValueError("wrong fixed residues")
        known = {}
        for key, node in seed["subtrees"].items():
            prefix = tuple(map(int, key.split("/")))
            if (prefix[:5] != fixed or len(prefix) > len(PRIMES)
                    or any(r not in range(p) for r,p in zip(prefix,PRIMES))):
                raise ValueError("incorrect partial location")
            known[prefix] = node
        initial = sum(inspect(v, k) for k, v in known.items())
        if initial != record["leaves"]:
            raise ValueError("source leaf count differs")
        began = time.monotonic()
        stats = {"loaded_subtrees":len(known),"loaded_leaves":initial,"new_lp_calls":0,
                 "reused_subtrees":0,"complete":False}
        def visit(prefix, live):
            if prefix in known:
                stats["reused_subtrees"] += 1
                return known[prefix]
            if time.monotonic() >= deadline:
                raise solver.Deadline
            if not live:
                residues = list(prefix) + [0] * (len(PRIMES) - len(prefix))
                if not all(any(n % p == r for p, r in zip(PRIMES, residues, strict=True))
                           for n in range(1, 433)):
                    raise ValueError("empty complement did not validate as a cover")
                raise CoverFound(residues)
            stats["new_lp_calls"] += 1
            w = solver.price(live, PRIMES[len(prefix):])
            if w is not None:
                inspect(w, prefix)
                known[prefix] = w
                return w
            p = PRIMES[len(prefix)]
            children = [visit((*prefix,r), [n for n in live if n%p != r]) for r in range(p)]
            branch = {"prime":p,"children":children}
            for r in range(p):
                known.pop((*prefix,r),None)
            known[prefix] = branch
            return branch

        sites = [i for i in range(1,433) if all(i%p != r for p,r in zip(PRIMES,fixed))]
        try:
            children = [visit((*fixed,r),[n for n in sites if n%13 != r]) for r in range(13)]
            tree = {"prime":13,"children":children}
            case = {"cutoff":149,"length":432,"profile":list(fixed),"tree":tree}
            stats["leaves"] = inspect(tree,fixed)
            stats["certificate"] = save_gz(destination/(label+".json.gz"),case)
            stats["complete"] = True
        except CoverFound as evidence:
            stats["counterexample"] = save_gz(destination/(label+".cover.json.gz"), {
                "index":idx, "length":432, "cutoff":149, "residues":evidence.residues})
        except solver.Deadline:
            compact = {}
            for k,node in sorted(known.items(),key=lambda row: (len(row[0]),row[0])):
                if not any(k[:j] in compact for j in range(5,len(k))):
                    compact[k] = node
            stats["frontier_roots"] = len(compact)
            stats["frontier_leaves"] = sum(inspect(v,k) for k,v in compact.items())
            stats["frontier"] = save_gz(destination/(label+".partial.json.gz"),
                {"index":idx,"profile":list(fixed),"width":432,"cutoff":149,
                 "subtrees":{"/".join(map(str,k)):v for k,v in compact.items()}})
        stats["seconds"] = round(time.monotonic()-began,3)
        stats["scipy"] = solver.scipy_version
        results[label] = stats
        (destination/"records.json").write_text(json.dumps(results,indent=2)+"\n")
        print("W843_CUTOFF_INTEGER",label,json.dumps(stats,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()
