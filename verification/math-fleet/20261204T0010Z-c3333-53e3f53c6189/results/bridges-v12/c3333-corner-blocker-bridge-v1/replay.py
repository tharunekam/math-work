#!/usr/bin/env python3
"""Bind the actual archived CNF blocker suffix to the original-name Lean table."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import tarfile

ROOT = Path(__file__).resolve().parents[1]
CAT = ROOT / "c3333-catalog-review"
ARCHIVE = CAT / "certificate-bundle.tar.gz"
TABLE = CAT / "source/projections-17.json"
LEAN = ROOT / "hosted-lean-bridges-v12/derived/PatternCatalogIndex35Review.lean"
BOARD = 17
HOLE_MIN = 1153
HOLE_MAX = HOLE_MIN + BOARD**2 - 1
TWO = {26: [3,194], 27: [131,192], 230: [0,2], 231: [0,128]}


def digest(data):
    return sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hole_id(code):
    row, col = divmod(code, 64)
    require(0 <= row < BOARD and col < BOARD, f"Invalid coordinate {code}")
    return HOLE_MIN + BOARD * row + col


def bit(variable):
    return 1 << (variable - HOLE_MIN)


def rejected(holes, negative, positive):
    return holes & negative == negative and holes & positive == 0


def verify():
    with ARCHIVE.open("rb") as stream:
        archive_hash = sha256()
        for chunk in iter(lambda: stream.read(65536), b""):
            archive_hash.update(chunk)
    require(archive_hash.hexdigest() == "aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612", "Archive pin")
    with tarfile.open(ARCHIVE, "r|gz") as archive:
        member = next(m for m in archive if m.name == "catalog-proof.cnf")
        require(member.isfile() and member.size == 722828, "Wrong CNF member")
        cnf = archive.extractfile(member).read()
    cnf_sha = digest(cnf)
    require(cnf_sha == "7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839", "Wrong CNF bytes")
    header, *rows = cnf.splitlines(keepends=True)
    require(header == b"p cnf 2308 56519\n" and len(rows) == 56519, "DIMACS dimensions")
    start = len(rows) - 662
    # In the saved cover prefix, each all-positive physical coverage clause ends
    # in its row-major hole variable; all its other alternatives are tile IDs.
    positive_cover = []
    required_exclusions = set()
    prefix_rows = set(rows[:start])
    for row in rows[:start]:
        if b"-" not in row:
            *lits, zero = map(int, row.split())
            require(zero == 0 and len(lits) > 1 and all(0 < n < HOLE_MIN for n in lits[:-1]), "Coverage inputs")
            positive_cover.append(lits[-1])
            required_exclusions.update(f"-{t} -{lits[-1]} 0\n".encode() for t in lits[:-1])
    require(required_exclusions <= prefix_rows, "Missing tile/hole mutual exclusion")
    hole_ids = list(range(HOLE_MIN, HOLE_MAX+1))
    require(positive_cover == hole_ids, "Coverage does not match all 289 row-major hole IDs")
    table_data = TABLE.read_bytes()
    require(digest(table_data) == "cdbf623e1a51a443b6cd7748872453d7c71ce8bd5762ee70a074bbee445ca845", "Witness projection pin")
    table = json.loads(table_data)
    require(len(table) == len({tuple(row) for row in table}) == 662, "Non-unique projection table")
    require({i:r for i,r in enumerate(table) if len(r) == 2} == TWO, "Four two-hole patterns")
    lean = LEAN.read_bytes()
    lean_sha = digest(lean)
    require(lean_sha == "402a893766edc2c38d5913590eb4f4a043bed870df75a8b96367f10f80ff95c2", "Lean literal source pin")
    text = lean.decode()
    for definition in [
        "def row (i : PatternIndex) : ℕ × ℕ × ℕ × ℕ := catalogRows[i.val]!",
        "def catalogIndex (i : PatternIndex) : ℕ := (row i).1",
        "def decode (n : ℕ) : Cell := (n / 64, n % 64)",
        "def pattern (i : PatternIndex) : Tile :=\n  {decode (row i).2.1, decode (row i).2.2.1, decode (row i).2.2.2}",
    ]:
        require(text.count(definition) == 1, "Lean pattern interpretation changed")
    body = text.split("def catalogRows : Array (ℕ × ℕ × ℕ × ℕ) := #[\n",1)[1].split("\n]",1)[0]
    parsed = []
    for line in body.splitlines():
        item = re.fullmatch(r"  \((\d+), (\d+), (\d+), (\d+)\),?",line)
        require(item is not None, "Unparsed Lean literal line")
        parsed.append(tuple(map(int,item.groups())))
    require(len(parsed) == 658 and parsed == [(i,*r) for i,r in enumerate(table) if len(r)==3], "Lean row order or projection mismatch")
    indexed = {i: (j, list(codes)) for j, (i,*codes) in enumerate(parsed)}
    all_bits = (1 << len(hole_ids)) - 1
    masks = []
    bindings = sha256()
    kinds = Counter()
    two_records = []
    for i, row in enumerate(rows[start:]):
        pattern = TWO[i] if i in TWO else indexed[i][1]
        require(pattern == sorted(set(pattern)), f"Unordered or duplicate code at row {i}")
        holes = list(map(hole_id,pattern))
        outside = [v for v in hole_ids if v not in holes] if i in TWO else []
        expected = [-v for v in holes] + outside
        require(row == (" ".join(map(str,expected))+" 0\n").encode(), f"Signed literal mismatch at original index {i}")
        *lits, zero = map(int,row.split())
        negative = sum(bit(-literal) for literal in lits if literal < 0)
        positive = sum(bit(literal) for literal in lits if literal > 0)
        require(not (negative & positive) and negative.bit_count() == len(holes), f"Overlapping polarities at {i}")
        require(positive == (all_bits ^ negative if i in TWO else 0), f"Extra-hole sign mask at {i}")
        masks.append((negative,positive))
        clause_number = start+i+1
        lean_index = None if i in TWO else indexed[i][0]
        bindings.update((json.dumps([i,lean_index,clause_number,pattern,lits],separators=(",",":"))+"\n").encode())
        kinds[(len(holes),len(outside))] += 1
        if i in TWO:
            two_records.append(dict(original_catalog_index=i,dimacs_clause=clause_number,codes=pattern,
                                    coordinates=[list(divmod(x,64)) for x in pattern],negative_hole_ids=holes,
                                    positive_outside_literals=len(outside)))
    # On all 662 catalog assignments the signed blocker matrix has a false diagonal
    # and true off-diagonal entries. Check each of the 4*287 extra-hole cases too.
    for i,(holes,_) in enumerate(masks):
        require([j for j,(neg,pos) in enumerate(masks) if rejected(holes,neg,pos)] == [i], f"Catalog assignment {i}")
    extension_count = 0
    for i in TWO:
        neg,pos = masks[i]
        for v in hole_ids:
            if not (neg & bit(v)):
                require(not rejected(neg | bit(v),neg,pos), f"Extra hole wrongly forbidden at {i}")
                extension_count += 1
    require(kinds == {(2,287):4,(3,0):658} and extension_count==1148,"Polarity totals")
    return dict(replay="corner_blocker_rows_to_Lean_catalog",matched=True,
                inputs={"archive":str(ARCHIVE.relative_to(ROOT)),"archive_sha256":archive_hash.hexdigest(),
                        "member":"catalog-proof.cnf","member_bytes":len(cnf),"member_sha256":cnf_sha,
                        "projection_table":str(TABLE.relative_to(ROOT)),"projection_sha256":digest(table_data),
                        "lean_source":str(LEAN.relative_to(ROOT)),"lean_sha256":lean_sha},
                dimacs_variables=2308,dimacs_clauses=len(rows),blocker_clause_range_one_based=[start+1,len(rows)],
                coverage_hole_ids=[HOLE_MIN,HOLE_MAX],coverage_rows_checked=len(positive_cover),
                tile_hole_pairwise_exclusions_checked=len(required_exclusions),
                positive_hole_means_no_listed_covering_tile_selected=True,ordered_blocker_rows=662,three_hole_lean_rows=len(parsed),
                two_hole_rows=two_records,three_hole_negative_literal_count=3,three_hole_positive_literal_count=0,
                catalog_assignments_checked_against_all_blockers=len(masks),signed_clause_assignment_pairs=len(masks)**2,
                two_hole_strict_one_extra_witnesses_checked=extension_count,
                exact_suffix_bytes_sha256=digest(b"".join(rows[start:])),ordered_binding_sha256=bindings.hexdigest(),
                three_hole_exactness_requires_at_most_three_holes=True,physical_to_CNF_kernel_bridge_checked=False,
                solver_or_proof_checker_executed=False,official_checked=False,full_root_accepted=False)


if __name__ == "__main__":
    print(json.dumps(verify(),indent=2))
