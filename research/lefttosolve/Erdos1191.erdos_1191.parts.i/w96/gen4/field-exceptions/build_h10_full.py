"""Compile an H10 exceptional-sum index using its already-bound regular packet."""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re


def read_values(source, name, count):
    raw = re.search(r"private def " + name + r"Blocks : Array ℕ := #\[(.*?)\]", source, re.S)
    fmt = re.search(r"packedGet " + name + r"Blocks (\d+) (\d+)", source)
    if not raw or not fmt:
        raise ValueError(f"missing packed table {name}")
    words = [int(v) for v in raw[1].split(",") if v.strip()]
    width, chunk = map(int, fmt.groups())
    mask = (1 << width) - 1
    return [(words[i // chunk] >> (width * (i % chunk))) & mask for i in range(count)]


def load_regular_generator(path):
    spec = importlib.util.spec_from_file_location("field_graph_packet", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def index_rows(marks, exceptions):
    values = {}
    for e in exceptions:
        for i, mark in enumerate(marks):
            total = marks[e] + mark
            pair = (min(e, i), max(e, i))
            previous = values.setdefault(total, pair)
            if previous != pair:
                raise ValueError(f"exceptional collision at {total}: {previous}, {pair}")
    sums = sorted(values)
    pairs = [values[t] for t in sums]
    pos = {t:j for j,t in enumerate(sums)}
    ranks = [pos[marks[e] + x] for e in exceptions for x in marks]
    for flat, j in enumerate(ranks):
        e = exceptions[flat // len(marks)]
        i = flat % len(marks)
        if pairs[j] != (min(e, i), max(e, i)):
            raise ValueError("rank replay failed")
    return sums, pairs, ranks


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('regular_root', type=Path)
    cli.add_argument('witness', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    old = args.regular_root
    lib = load_regular_generator(old / 'build_regular_packet.py')
    source = (old / 'packets/W96H10Regular.lean').read_text()
    meta = json.loads((old / 'packets/H10-checks.json').read_text())
    raw = args.witness.read_bytes()
    if sha256(raw).hexdigest() != meta['witness_sha256'] or sha256(source.encode()).hexdigest() != meta['lean_sha256']:
        raise ValueError('input SHA-256 differs from the regular-packet receipt')
    marks = json.loads(raw)['marks']
    n, ne = meta['input_marks'], meta['exceptional_marks']
    if marks != read_values(source, 'inputAt', n):
        raise ValueError('regular-packet input table differs from the original witness')
    exceptions = read_values(source, 'exceptionIndex', ne)
    sums, pairs, ranks = index_rows(marks, exceptions)
    last = len(sums) - 1
    power = read_values(source, 'powerAt', meta['prime'])
    root = read_values(source, 'rootAt', meta['prime'])
    lift = read_values(source, 'liftAt', meta['prime'])
    p, inv, shift = meta['prime'], meta['inverse'], meta['rotation']
    for t in sums:
        d = (t + 2*shift)*inv
        m = d*((p+1)//2) % p
        r = root[(m*m-power[d % (p-1)]) % p]
        if r < p:
            a, b = lift[(m+r) % p], lift[(m-r) % p]
            if a and b and a+b == t+2:
                raise ValueError(f'exceptional/regular collision at {t}')
    if len(sums) != meta['residual_unordered_pairs']:
        raise ValueError('exceptional coverage total differs')
    header = ('namespace W96H10FieldFull\n\nopen W96AffineFieldGraph W96IndexedExceptions W96H10Regular\n'
              'set_option maxRecDepth 4000\nset_option maxHeartbeats 4000000\n')
    modules = {}
    def save(module, dependencies, blocks):
        imports = '\n'.join('import ' + d for d in dependencies)
        descriptions = {
            'W96H10FieldData': 'Packed exceptional-pair indices for the H10 Sidon witness.',
            'W96H10FieldKeyOrder': 'Certificates for the ordering of H10 marks and exceptional sums.',
            'W96H10FieldFull': 'The H10 coefficient-one dyadic Sidon certificate.',
        }
        description = descriptions.get(module, 'Checked rows of the H10 exceptional-pair table.')
        modules[module] = (imports+'\n\n/-! '+description+' -/\n\n'+header+'\n'+'\n'.join(blocks)+'\nend W96H10FieldFull\n').encode()
    def checks(label, bound):
        return lib.render_checks(label,bound,128).replace('private theorem '+label+'_all','theorem '+label+'_all')
    data = []
    for name, table in [('rankAt', ranks), ('smallIndex', [a for a,b in pairs]), ('largeIndex', [b for a,b in pairs])]:
        data.append(lib.render_table(name, table, 128))
    data.append('def lower (i : ℕ) : ℕ := inputAt (smallIndex i)\n'
                'def key (i : ℕ) : ℕ := lower i + inputAt (largeIndex i)\n'
                'def sortedKey : ℕ → Bool := adjacent key\n'
                'def rankStep : ℕ → Bool := adjacent inputAt\n')
    save('W96H10FieldData',['W96H10Regular','W96IndexedExceptions'],data)
    save('W96H10FieldKeyOrder',['W96H10FieldData'],[checks('sortedKey',last),checks('rankStep',n-1)])
    rowModules=[]
    for start in range(0,ne,6):
        name=f'W96H10FieldRows{start}'
        rows=[]
        for e in range(start,min(start+6,ne)):
            rows.append(f'def pair{e} : ℕ → Bool := pairOK {n} {last} inputAt exceptionalAt rankAt key lower rejects {e}\n')
            rows.append(checks(f'pair{e}',n))
        save(name,['W96H10FieldData'],rows)
        rowModules.append(name)
    out = []
    out.append(f'private theorem rows : ∀ e : Fin {ne}, BlockTrue '
               f'(pairOK {n} {last} inputAt exceptionalAt rankAt key lower rejects e.val) 0 {n} := by\n'
               '  intro e\n  fin_cases e\n'+''.join(f'  · exact pair{e}_all\n' for e in range(ne)))
    out.append(f'theorem sidon : IsSidon {{x : ℕ | x ∈ marks}} :=\n'
               f'  sidon_checked (ne := {ne}) (last := {last}) inputAt exceptionalAt rankAt key lower rejects\n'
               '    {x : ℕ | x ∈ regular} regular_sidon (fun _ h => marks_covered h)\n'
               '    (fun _ h => rejects_regular h) sortedKey_all rows\n')
    out.append('''private theorem atRank_mem (i : Fin 1025) : inputAt i.val ∈ marks :=
  List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩

private theorem point_bound (i : Fin 1025) : inputAt i.val < 11534337 := by
  have lo := (strict_of_adjacent inputAt rankStep_all).monotone (show i ≤ (Fin.last 1024) from Nat.le_of_lt_succ i.isLt)
  have last : inputAt 1024 < 11534337 := by decide +kernel
  exact lt_of_le_of_lt lo last

private theorem caps : ∀ k : Fin 11, inputAt (2 ^ k.val) ≤ 1 * (k.val + 1) * (2 ^ k.val) ^ 2 := by
  decide +kernel

theorem coefficient_one : W69Compact.Prefix (fun k => 2^k) (fun k => 1*(k+1)*(2^k)^2) 10 := by
  let f : Fin 1025 → Fin 11534337 := fun i => ⟨inputAt i.val, point_bound i⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j h
    exact strict_of_adjacent inputAt rankStep_all h
  · intro i j u v eqn
    exact sidon _ (atRank_mem i) _ (atRank_mem j) _ (atRank_mem u) _ (atRank_mem v) eqn
  · intro k i hi
    change inputAt i.val ≤ 1 * (k.val + 1) * (2 ^ k.val) ^ 2
    change i.val = 2 ^ k.val at hi
    rw [hi]
    exact caps k

theorem feasible_iff_positive {H D : ℕ} (short : H ≤ 10) :
    W69Compact.Prefix (fun k => 2^k) (fun k => D*(k+1)*(2^k)^2) H ↔ 0 < D :=
  W96FiniteOrder.feasible_iff_positive_of_witness short coefficient_one

''')
    save('W96H10FieldFull',['W96FiniteOrder','W96H10FieldKeyOrder',*rowModules],out)
    args.output.mkdir(exist_ok=True)
    for name, raw_module in modules.items():
        (args.output/(name+'.lean')).write_bytes(raw_module)
    print(json.dumps(dict(input_sha256=sha256(raw).hexdigest(),regular_module_sha256=meta['lean_sha256'],
                          modules={k+'.lean':{'sha256':sha256(v).hexdigest(),'bytes':len(v)} for k,v in modules.items()},
                          generator_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),input_count=n,
                          exceptional_count=ne,directed_rows=n*ne,distinct_exceptional_sums=len(sums),
                          algebraic_pairs=meta['regular_unordered_pairs'],all_pairs=n*(n+1)//2),
                     sort_keys=True,indent=2))


if __name__=='__main__':
    main()
