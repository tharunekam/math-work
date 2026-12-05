"""Render the W140 Erdős 107 H4.R1.H1 certificate from the immutable W93 proof infrastructure.

W40 and W93 supplied the geometric rules, adapter, RUP replay and numeric checker.
W126 supplied the integer tables and slice renderer. W140 supplies the distinct seven
hypotheses, stage binding, independent certificate, and seven-pin consistency check.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import importlib.util
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    sys.modules[name] = obj
    spec.loader.exec_module(obj)
    return obj


def checked_change(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(f"unexpected occurrences of {old!r}")
    return text.replace(old, new)


def numeral(n):
    decimal = str(n)
    hexa = hex(n)
    return decimal if len(decimal) <= len(hexa) else hexa


def ar(name, entries):
    return f"def {name} : Array Nat := #[" + ",".join(map(numeral, entries)) + "]"


def grouped(values, chunk):
    for i in range(0, len(values), chunk):
        yield values[i:i + chunk]


def table(name, values, chunk):
    pages = list(grouped(values, chunk))
    lines = [ar(f"{name}{i}", page) for i, page in enumerate(pages)]

    def tree(lo, hi):
        if hi == lo + 1:
            return f"{name}{lo}"
        mid = (lo + hi) // 2
        return f"(if i < {mid * chunk} then {tree(lo, mid)} else {tree(mid, hi)})"

    lines.append(f"def {name}Read (i : Nat) := ({tree(0, len(pages))}).getD (i % {chunk}) 0")
    return lines


def make_dictionary(name, rows, width, cbits, nbits):
    """Local prefix codes, with an absolute literal for symbols outside the dictionaries."""
    encoded, first, second = [], [], []
    for group in grouped(rows, 256):
        frequencies = Counter(sym for row in group for sym in row)
        order = sorted(frequencies, key=lambda sym: (-frequencies[sym], sym))
        a = order[:1 << cbits]
        b = order[len(a):len(a) + (1 << nbits)]
        first.append(sum(sym << (width * i) for i, sym in enumerate(a)))
        second.append(sum(sym << (width * i) for i, sym in enumerate(b)))
        code = {sym: (i << 1, 1 + cbits) for i, sym in enumerate(a)}
        code.update({sym: ((i << 2) + 1, 2 + nbits) for i, sym in enumerate(b)})
        for row in group:
            word = 1
            for sym in reversed(row):
                symbol, length = code.get(sym, ((sym << 2) + 3, width + 2))
                word = (word << length) + symbol
            encoded.append(word)
    csize, nsize, radix = 1 << cbits, 1 << nbits, 1 << width
    lines = table(name, encoded, 64) + [ar(name + "A", first), ar(name + "B", second)]
    lines.extend([
        f"def {name}Decode (p q : Nat) : Nat → Nat → List Nat",
        "  | 0, _ => []",
        "  | n+1, x => if x ≤ 1 then [] else",
        f"    if x % 2 = 0 then ((p >>> ({width} * ((x >>> 1) % {csize}))) % {radix}) :: {name}Decode p q n (x >>> {1+cbits})",
        f"    else if x % 4 = 1 then ((q >>> ({width} * ((x >>> 2) % {nsize}))) % {radix}) :: {name}Decode p q n (x >>> {2+nbits})",
        f"    else ((x >>> 2) % {radix}) :: {name}Decode p q n (x >>> {2+width})",
        f"def {name}List (i : Nat) := {name}Decode ({name}A.getD (i / 256) 0) ({name}B.getD (i / 256) 0) {max(map(len,rows))} ({name}Read i)",
    ])
    return "\n".join(lines) + "\n"


TARGET = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1'
PARENT = TARGET.rsplit('.', 1)[0]


def transform_reference(source, parent_path):
    """Bind all seven hypotheses in the same order as the official H1 definition."""
    from geometric_cnf import FIXED
    old = 'Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1'
    source = source.replace(old, PARENT.replace('.', '_'))
    source = source.replace(PARENT.replace('.', '_') + '.H3', PARENT.replace('.', '_') + '.H1')
    official = parent_path.read_text()
    canonical = official.split('def H1 : Prop :=', 1)[1].split('joined 4 4 ∨ joined 5 3', 1)[0]
    units = [(int(a), int(b), int(c), d == 'true')
             for a, b, c, d in re.findall(r'g (\d+) (\d+) (\d+) = (true|false)', canonical)]
    assert tuple(units) == FIXED
    lean_sign = lambda t: 'true' if t else 'false'
    compact = ','.join('((%d,%d,%d),%s)' % (a,b,c,lean_sign(t)) for a,b,c,t in FIXED)
    source, n = re.subn(r'(def units : List W40Rules.Unit := )\[.*?\]', lambda m: m[1] + '['+compact+']', source, flags=re.S)
    assert n == 1
    a = source.index('      g 6 7 8 = true →', source.index('theorem semanticToH3'))
    b = source.index('Outcome g) :', a)
    premises = ['g %d %d %d = %s' % (i,j,k,lean_sign(t)) for i,j,k,t in FIXED]
    source = source[:a] + '      ' + ' → '.join(premises[:4]) + ' →\n      ' + ' → '.join(premises[4:]) + ' → ' + source[b:]
    source = source.replace('semanticToH3','semanticToStep')
    for old,new in [('h345','h456'),('h101112','h8_10_11'),('h7910','h11_12_13')]:
        source = source.replace(old,new)
    source = source.replace('/- Credit: @tharunekam. Finite H3 of @paulogeyer\'s reduction (upstream PR 168678).',
        '/-! Credit: @tharunekam. Finite H1 of @paulogeyer\'s reduction (upstream PR 168722).')
    source = source.replace('from the verified W40 work on a different branch of the reduction.',
        'from W40. This W140 proof uses the W93 replay and geometric bridge with a new trace.')
    source = source.replace('by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all <;> omega',
                            'by_cases b : (W93Proof.opp v) % 2 = 1 <;> simp_all')
    assert 'OMA.solution : OMA.R_' + PARENT.replace('.','_') + '.H1 :=' in source
    return source


def run(args):
    source_root = args.w93.resolve()
    files = [
        (next((source_root / 'proofs').glob('*.lean')), 'a54f8f786691aebd4417c28b8680467b42e1a58cc816d94bf9c7769b0926530a'),
        (source_root / 'replay/trim.py', 'f7e039b7002aabd2237b9593c86d8748528d5ab479de8994aa1f4106ce1ed3fb'),
        (source_root / 'cert/check_numeric_submission.py', 'faeccd1f430c7760385954e868689553e6a7973316d154be3946f383d5285977'),
    ]
    for path, expected in files:
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f'Unexpected W93 prerequisite: {path}')
    if sha256(args.parent.read_bytes()).hexdigest() != '30fd9b1c698b8d66c10f7846772c2498032ff37d652804716960b685ebd8704d':
        raise ValueError('Unexpected canonical reduction')
    template = transform_reference(files[0][0].read_text(), args.parent)
    cnf = module("geometric_cnf", ROOT / "geometric_cnf.py")
    trim = module("trim", source_root / "replay" / "trim.py")
    with TemporaryDirectory() as tmp:
        lrat = Path(tmp) / "trace"
        lrat.write_bytes(gzip.decompress(args.certificate.read_bytes()))
        variables, all_rows, base, steps = trim.trim_lrat(lrat)
        lrat_hash = sha256(lrat.read_bytes()).hexdigest()
    direct_dimacs = 'p cnf %d %d\n' % (len(variables),len(all_rows)) + ''.join(
        ' '.join(map(str,clause))+' 0\n' for _,clause in all_rows)
    if (ROOT / 'H1.cnf').is_file():
        assert direct_dimacs.encode() == (ROOT / 'H1.cnf').read_bytes()
    orig = base + [i for i, _, _ in steps]
    pos = {v: i for i, v in enumerate(orig)}
    clauses = [all_rows[i - 1][1] for i in base] + [c for _, c, _ in steps]
    used = sorted({abs(l) for c in clauses for l in c})
    var = {v: i for i, v in enumerate(used)}
    assert clauses[-1] == [] and (len(set(orig)) == len(orig))
    literals = [[2 * var[abs(l)] + int(l > 0) for l in clause] for clause in clauses]
    reasons = [[pos[j] for j in hints] for _, _, hints in steps]
    lit_width = (2 * len(used) - 1).bit_length()
    hint_width = (len(orig) - 1).bit_length()
    boundary = len(base)
    pieces = [template[:template.index("def lit0 : ")]]
    pieces.append(make_dictionary("lit", literals, lit_width, 5, 6))
    pieces.append(make_dictionary("reason", reasons, hint_width, 7, 8))
    common = template[template.index("def db (i : Nat)"):template.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice")]
    pieces.append(checked_change(common, "reasonList (i - 4908)", f"reasonList (i - {boundary})"))
    def slices(lo, hi, stride, name, predicate, checker, join, depth):
        nodes = []
        for start in range(lo, hi, stride):
            stop = min(start + stride, hi)
            pieces.append(f"set_option maxRecDepth {depth} in\nset_option maxHeartbeats 0 in\n"
                f"def {name}{start} : PLift ({predicate} {start} {stop}) := ⟨{checker} (n := {stop-start}) (by decide +kernel)⟩\n")
            nodes.append(f"{name}{start}.down")
        while len(nodes)>1:
            nodes = [f"({join} {pair[0]} {pair[1]})" if len(pair)==2 else pair[0] for pair in grouped(nodes,2)]
        return nodes[0]
    proof_span = slices(boundary,len(orig),24,"slice","Slice","sliceOfCheck","joinSlices",100000)
    last=len(orig)-1
    pieces.append(f"""theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < {boundary} → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := {last}) hop inputs (fun i lo hi => {proof_span} i lo (by omega)) {last} (by decide)
  have he : db {last} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W93Proof
""")
    geo = template[template.index("namespace W93Geom"):template.index("set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef source")]
    atom_codes = []
    for id in used:
        kind, a, b, c = variables[id-1]
        atom_codes.append(256*a + 16*b + c + 4096*(kind=="auxiliary"))
    geo,count = re.subn(r"(?m)^def physical : Array Nat := #\[.*\]$", ar("physical",atom_codes),geo)
    assert count == 1
    pieces.append(geo)
    source_span = slices(0,boundary,64,"source","SourceSlice","sourceChecked","sourceJoin",50000)
    pieces.append(f"""theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ({source_span} i (Nat.zero_le i) hi)
end W93Geom
""")
    pieces.append(template[template.index("namespace W93Bridge"):])
    source = "".join(pieces)
    numeric_check = module("w93_table_check",source_root/"cert"/"check_numeric_submission.py")
    numeric_check.checked_table(source,"lit",literals,lit_width,5,6)
    numeric_check.checked_table(source,"reason",reasons,hint_width,7,8)
    assert '"' not in source and source.count("theorem OMA.solution :") == 1
    args.output.write_text(source)
    print(json.dumps(dict(branch="H1",bytes=args.output.stat().st_size,source_sha256=sha256(args.output.read_bytes()).hexdigest(),
        lrat_sha256=lrat_hash,cnf_sha256=sha256(direct_dimacs.encode()).hexdigest(), used_inputs=boundary,
        learned=len(steps),hints=sum(map(len,reasons)),variables=len(used),physical_variables=len(variables)),indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--w93",type=Path,required=True)
    parser.add_argument("--parent",type=Path,required=True)
    run(parser.parse_args())
