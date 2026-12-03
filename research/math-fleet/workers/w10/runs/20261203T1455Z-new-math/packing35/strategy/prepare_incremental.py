"""Prepare selector cubes from the coordinator's exact one-small-corner CNF.

No large solver is launched. The actual generator segment is evaluated with
one-small-corner arguments, then every byte is hashed against the running
model. Selector IDs come from that evaluation, not guessed offsets.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import shutil
from types import SimpleNamespace
import sys

sys.dont_write_bytecode = True
import signed_model as m

ROOT = Path(__file__).resolve().parent
GENERATOR = ROOT.parent / "family_search.py"
BASE_CNF = Path("/tmp/w10-180210011b6a-packing/families/one-small-corner.cnf")
OUTPUT = Path("/tmp/w10-180210011b6a-packing/strategy/incremental")


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def transpose_pattern(pattern):
    return tuple(sorted(64*(n % 64)+(n // 64) for n in pattern))


def main():
    source = GENERATOR.read_text()
    start = source.index("if args.family=='opposite-two':")
    end = source.index("tag=args.family", start)
    exact_generator_segment = source[start:end]
    ns = dict(m=m, args=SimpleNamespace(family="one-small-corner", pair=None))
    exec(compile(exact_generator_segment, str(GENERATOR), "exec"), ns)
    clauses, maximum, flags = ns["cs"], ns["num"], ns["flags"]
    patterns = [tuple(sorted(p)) for p in m.patterns() if len(p) <= 3]
    assert len(flags) == len(patterns) == 662
    assert len(set(flags)) == len(flags)
    assert clauses.count(flags) == 1
    h = hashlib.sha256()
    h.update(f"p cnf {maximum} {len(clauses)}\n".encode("ascii"))
    for clause in clauses:
        h.update((" ".join(map(str, clause)) + " 0\n").encode("ascii"))
    actual_sha = digest(BASE_CNF)
    assert h.hexdigest() == actual_sha, (h.hexdigest(), actual_sha)
    lookup = {p: f for p, f in zip(patterns, flags)}
    assert len(lookup) == 662
    records = []
    for index, (p, flag) in enumerate(zip(patterns, flags)):
        transposed = transpose_pattern(p)
        assert transposed in lookup
        assert transpose_pattern(transposed) == p
        records.append(dict(catalog_index=index, flag=flag, hole_count=len(p),
                            hole_codes=p, holes=[divmod(n, 64) for n in p],
                            transpose_flag=lookup[transposed],
                            transpose_representative=p <= transposed))
    # Exact whole-board tile permutation under (r,c) -> (c,r).
    tile_lookup = {t: i+1 for i, t in enumerate(ns["tiles"])}
    for r, c, i, j in ns["tiles"]:
        assert (c, r, j, i) in tile_lookup
        assert {(b, a) for a, b in m.baseline.cells((r, c, i, j))} == m.baseline.cells((c, r, j, i))
    # Order two-hole patterns before three-hole ones; retain the original
    # catalog index as a final deterministic tie-breaker.
    full = sorted(records, key=lambda x: (x["hole_count"], x["catalog_index"]))
    reduced = [r for r in full if r["transpose_representative"]]
    OUTPUT.mkdir(parents=True, exist_ok=True)
    inputs = []
    for tag, rows in (("all-662", full), ("transpose-representatives", reduced)):
        path = OUTPUT / ("one-small-corner-" + tag + ".inccnf")
        with BASE_CNF.open("rb") as src, path.open("wb") as out:
            assert src.readline().startswith(b"p cnf ")
            out.write(b"p inccnf\n")
            shutil.copyfileobj(src, out)
            for row in rows:
                out.write(f"a {row['flag']} 0\n".encode("ascii"))
        inputs.append(dict(tag=tag, file=str(path), sha256=digest(path),
                           cubes=len(rows), cube_to_catalog=[r["catalog_index"] for r in rows],
                           cube_to_flag=[r["flag"] for r in rows]))
    meta = dict(
        base_cnf=str(BASE_CNF), base_cnf_sha256=actual_sha,
        generator=str(GENERATOR), generator_sha256=digest(GENERATOR),
        generator_segment_sha256=hashlib.sha256(exact_generator_segment.encode()).hexdigest(),
        exact_regeneration_matches=True, variables=maximum, clauses=len(clauses),
        selector_or_clause_occurrences=1, selector_count=len(flags),
        selector_min=min(flags), selector_max=max(flags),
        pattern_hole_counts=dict(Counter(map(len, patterns))),
        transpose_fixed_patterns=sum(transpose_pattern(p) == p for p in patterns),
        transpose_orbit_count=len(reduced),
        transposed_placement_count=len(tile_lookup),
        mapping=records, incremental_inputs=inputs,
        scope="Inputs and finite mapping checks only; no large incremental solve has run.",
        full_cover_argument="The base contains the disjunction of all662 selector flags. Each cube assumes one flag true.",
        transpose_cover_argument=(
            "Transpose fixes the board and NW corner; it maps V placements bijectively and sends each NW hole pattern to its recorded partner. "
            "Global<=15, NW<=3 and D(H)=(1,1,1,1) are preserved. For each geometric solution its transpose extends to valid Sinz and adder auxiliary variables. "
            "Therefore at least one cube in each transpose orbit suffices for satisfiability coverage. This is semantic, not a literal permutation of auxiliary variables."))
    (ROOT / "incremental-model.json").write_text(json.dumps(meta, indent=2)+"\n")
    print(json.dumps({k: v for k, v in meta.items() if k not in ("mapping", "incremental_inputs")}, indent=2))
    print(json.dumps([{k: v for k, v in rec.items() if not k.startswith("cube_to_")} for rec in inputs], indent=2))


if __name__ == "__main__":
    main()
