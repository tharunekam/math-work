"""Check a pinned W245 archive for the two Fang registered propositions; stdout is JSON."""
import gzip, hashlib, io, json, re, sys, zipfile
from pathlib import Path

ROOT = "Erdos470.erdos_470.variants.odd_weird_10_pow_21"
SIBLING = "Erdos470.erdos_470.variants.odd_weird_prime_div"
TARGETS = [ROOT + ".R1.H1.R2.H3.R1.H3.R1.H2", ROOT + ".R1.H1.R2.H3.R1.H4.R1.H3"]
EXPECTED = "f229e9a8520717d269584b34d2543485a1736782751efa521d591bece0dc2a28"
SHA = re.compile(r"[0-9a-f]{40}")
R = re.compile(r"R[1-9][0-9]*")
H = re.compile(r"H[1-9][0-9]*")
def ancestors(t):
    names = [ROOT]
    name = ROOT
    for component in t[len(ROOT)+1:].split("."):
        name += "." + component
        if H.fullmatch(component):
            names.append(name)
    return names
def classify(path, target):
    m = re.fullmatch(r"(proofs|reductions)/(.+)\.lean",path)
    if m is None:
        return None
    directory, name = m.groups()
    if directory == "proofs":
        name = name.removesuffix(".disproof")
    if directory == "proofs" and name == target:
        return "exact proof or disproof"
    if name.startswith(target + ".R"):
        return "file beneath selected target"
    chain = ancestors(target)
    if directory == "proofs" and name in chain:
        return "ancestor proof or disproof"
    if directory == "reductions" and "." in name:
        parent, child = name.rsplit(".",1)
        if parent in chain and R.fullmatch(child):
            return "ancestor reduction (inspect obligations)"
    return None
def run(payload):
    if hashlib.sha256(payload).hexdigest() != EXPECTED:
        raise ValueError("wrong archive bytes")
    seen = set()
    matches = {t:[] for t in TARGETS}
    family = {}
    endpoints = 0
    zero_versions = []
    with zipfile.ZipFile(io.BytesIO(payload)) as archive:
        clearance = json.loads(archive.read("clearance.json"))
        if clearance["terminal_profiles"]["gaps"] != 0:
            raise ValueError("unresolved source rows")
        with archive.open("current-changed-paths.jsonl.gz") as raw, gzip.GzipFile(fileobj=raw) as stream:
            for line in stream:
                row = json.loads(line)
                pr, base, head = row["pr"], row["base"], row["head"]
                paths, changed = row["paths"], row["changed"]
                if pr in seen or not SHA.fullmatch(base) or not SHA.fullmatch(head):
                    raise ValueError("invalid immutable PR identity")
                if len(paths) != len(set(paths)):
                    raise ValueError("duplicate path endpoint")
                if changed is None:
                    if {194321:100795,194681:101539}.get(pr) != len(paths):
                        raise ValueError("unknown large-diff certificate")
                elif type(changed) is not int or not 0 <= changed <= len(paths):
                    raise ValueError("bad changed count")
                seen.add(pr)
                if not paths:
                    zero_versions.append({"pr":pr, "base":base, "head":head})
                endpoints += len(paths)
                hits = sorted(p for p in paths if p.startswith(tuple(d+s for d in ("proofs/","reductions/") for s in (ROOT,SIBLING))))
                if hits:
                    family[pr] = {"base":base,"head":head,"paths":hits}
                    for p in hits:
                        for t in TARGETS:
                            kind = classify(p,t)
                            if kind: matches[t].append([pr,p,kind])
    if len(seen) != 6464:
        raise ValueError("source membership differs")
    return {"artifact":15947588488,"archive_sha256":EXPECTED,"heads":len(seen),"all_path_endpoints":endpoints,
            "empty_lists_requiring_tree_evidence":zero_versions,
            "scope":clearance["scope"],"cutoff":clearance["terminal_profiles"]["check_end"],
            "matches":matches,"family":family}
if __name__ == "__main__":
    data = sys.stdin.buffer.read() if sys.argv[1] == "-" else Path(sys.argv[1]).read_bytes()
    print(json.dumps(run(data),sort_keys=True,indent=2))
