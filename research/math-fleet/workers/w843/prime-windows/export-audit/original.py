"""Inventory declaration envelopes in the pinned original Lean 4.33.1 export.

The projection follows Export.lean at leanprover/lean4export 15f6055e,
which emits compact JSON with sorted keys. It retains only the names and
constant expressions relevant to the five headline statement headers.
"""
import hashlib
import io
import json
import sys

KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SIZE = 61570595788
SHA256 = "5ea74b912147c5c93cc2b6d70cc727cf908df2f62ac6a20480a3fa02f6be244e"
TARGETS = {
    "riemannHypothesis": "RiemannHypothesis",
    "riemannZeta_eq_zero_re": "RiemannZetaZerosOnLine",
    "LFunction_ne_zero_of_half_lt_re": "DirichletLNonvanishingRightOfHalf",
    "LFunction_eq_zero_re": "DirichletLZerosOnLine",
    "LFunction_eq_zero_re_of_isPrimitive": "PrimitiveDirichletLZerosOnLine",
}
AXIOMS = {("Classical", "choice"), ("Quot", "sound"), ("propext",)}
NAMES = AXIOMS | {(x,) for x in [*TARGETS, *TARGETS.values()]}
PREFIXES = {name[:i] for name in NAMES for i in range(1, len(name) + 1)}
RELEVANT = (b'{"meta":', b'{"in":', b'{"const":', b'{"axiom":', b'{"def":', b'{"thm":')


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Projection:
    def __init__(self):
        self.meta = None
        self.names = {0: ()}
        self.types = {}
        self.definitions = {}
        self.theorems = {}
        self.axioms = {}

    def update(self, row):
        if "meta" in row:
            require(self.meta is None, "duplicate meta record")
            self.meta = row["meta"]
        elif "in" in row and "str" in row:
            name = row["str"]
            if name["pre"] in self.names:
                full = self.names[name["pre"]] + (name["str"],)
                if full in PREFIXES:
                    self.names[row["in"]] = full
        elif "const" in row:
            elem = row["const"]
            name = self.names.get(elem["name"])
            if name is not None and len(name) == 1 and name[0] in TARGETS.values() and elem["us"] == []:
                self.types[row["ie"]] = name[0]
        elif "axiom" in row:
            decl = row["axiom"]
            name = self.names.get(decl["name"])
            require(name in AXIOMS, f"unexpected axiom name ID {decl['name']}, resolved {name!r}")
            require(name not in self.axioms and decl["isUnsafe"] is False, f"duplicate or unsafe axiom {name}")
            self.axioms[name] = decl["type"]
        elif "def" in row or "thm" in row:
            kind = "def" if "def" in row else "thm"
            decl = row[kind]
            name = self.names.get(decl["name"])
            if name is None or len(name) != 1:
                return
            name = name[0]
            if kind == "def" and name in TARGETS.values():
                require(name not in self.definitions and decl["levelParams"] == [] and decl["safety"] == "safe",
                        f"duplicate or unexpected definition header {name}")
                self.definitions[name] = decl["value"]
            if kind == "thm" and name in TARGETS:
                actual = self.types.get(decl["type"])
                require(actual == TARGETS[name] and name not in self.theorems and decl["levelParams"] == [],
                        f"statement header mismatch for {name}: {actual!r}")
                require(type(decl["value"]) is int and decl["value"] >= 0, f"invalid proof tag {name}")
                self.theorems[name] = {"statement": actual, "type_expression": decl["type"],
                                      "proof_expression": decl["value"]}

    def finish(self):
        require(self.meta is not None and self.meta["lean"] == {"githash": KERNEL, "version": "4.33.1"}
                and self.meta["format"]["version"] == "3.1.0"
                and self.meta["exporter"] == {"name": "lean4export", "version": "3.1.0"}, "metadata mismatch")
        require(set(self.axioms) == AXIOMS, "unexpected axiom inventory")
        require(self.theorems.keys() == TARGETS.keys(), "missing theorem")
        require(set(self.definitions) == set(TARGETS.values()), "missing proposition definition")
        return {"metadata": self.meta, "axiom_declarations": {".".join(n): i for n, i in self.axioms.items()},
                "proposition_definition_value_tags": self.definitions, "theorem_headers": self.theorems}


def scan(stream, expected_size, expected_sha, chunk_size=4 << 20):
    projection = Projection()
    digest = hashlib.sha256()
    total = records = 0
    pending = b""
    while chunk := stream.read(chunk_size):
        digest.update(chunk)
        total += len(chunk)
        lines = (pending + chunk).split(b"\n")
        pending = lines.pop()
        records += len(lines)
        for line in lines:
            if line.startswith(RELEVANT):
                projection.update(json.loads(line))
    require(not pending and total == expected_size and digest.hexdigest() == expected_sha, "export byte identity mismatch")
    return {"scope": "axiom declaration inventory and literal statement headers; proof terms are not type-checked",
            "records_scanned": records, "bytes": total, "sha256": digest.hexdigest(), **projection.finish()}


def self_test():
    rows = [{"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"},
                      "format": {"version": "3.1.0"}, "lean": {"githash": KERNEL, "version": "4.33.1"}}}]
    names = {(): 0}
    for name in sorted(PREFIXES | {("Classical.choice",)}, key=lambda n: (len(n), n)):
        names[name] = len(names)
        rows.append({"in": names[name], "str": {"pre": names[name[:-1]], "str": name[-1]}})
    for name in sorted(AXIOMS):
        rows.append({"axiom": {"name": names[name], "type": 3, "levelParams": [], "isUnsafe": False}})
    for i, (theorem, target) in enumerate(TARGETS.items()):
        rows.extend([{"def": {"name": names[(target,)], "type": 3, "value": 5, "levelParams": [], "safety": "safe"}},
                     {"const": {"name": names[(target,)], "us": []}, "ie": i + 7},
                     {"thm": {"name": names[(theorem,)], "type": i + 7, "value": 200, "levelParams": []}}])

    def run(items):
        raw = b"".join((json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n").encode() for r in items)
        return scan(io.BytesIO(raw), len(raw), hashlib.sha256(raw).hexdigest(), chunk_size=19)

    result = run(rows)
    require(len(result["theorem_headers"]) == 5 and len(result["axiom_declarations"]) == 3, "projection fixture")
    alien = {"axiom": {"name": names[("Classical.choice",)], "type": 1, "isUnsafe": False}}
    wrong = {"thm": {**rows[-1]["thm"], "type": 7}}
    for example in (rows + [alien], rows[:-1] + [wrong], rows[:-1], rows + [rows[-1]]):
        try:
            run(example)
        except ValueError:
            continue
        raise ValueError("invalid fixture passed")
    print("Five target headers and three axiom declarations preserved; four negative fixtures rejected.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        self_test()
    elif sys.argv[1:]:
        raise SystemExit("unknown arguments")
    else:
        print(json.dumps(scan(sys.stdin.buffer, SIZE, SHA256), indent=2))
