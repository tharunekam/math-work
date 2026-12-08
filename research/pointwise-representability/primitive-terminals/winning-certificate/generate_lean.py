"""Generate closed Lean instances for SunOptimalWindow from the portable certificate."""
import argparse
import json
from pathlib import Path


def orbit(base, modulus):
    values = []
    value = 1 % modulus
    while value not in values:
        values.append(value)
        value = value * base % modulus
    return values


def generate(record, name, out, chunk):
    a, b = record['alpha'], record['beta']
    z, rules, words = record['gap_mod_eight'], record['rules'], record['words']
    modules = []

    def emit(suffix, imports, body):
        module = name + suffix
        lines = (['prelude'] + ['import lemmas.' + s for s in imports] +
                 ['', 'namespace ' + name, 'open SunOptimalWindow', 'set_option maxRecDepth 10000', ''] +
                 body + ['end ' + name, ''])
        if suffix == '':
            lines += ['#print axioms ' + name + '.complete_pair', '']
        contents = '\n'.join(lines)
        path = out / (module + '.lean')
        if path.exists() and path.read_text() != contents:
            raise FileExistsError(f'{path} contains different source')
        path.write_text(contents)
        modules.append(module)
        return module

    data = []
    for m in sorted({m for m, _ in rules}):
        data += [f'def nine{m} : List Nat := {orbit(9,m)}',
                 f'def fiveSq{m} : List Nat := {orbit(25,m)}']
    data += ['def rules : Array Rule := #['] + [
        f'  ⟨{m},{r},nine{m},fiveSq{m}⟩' + (',' if i+1 < len(rules) else ']')
        for i,(m,r) in enumerate(rules)]
    data += ['def words : Array Nat := #['] + [
        '  ' + w + (',' if i+1 < len(words) else ']') for i,w in enumerate(words)]
    data += ['def word (i : Nat) : Nat := words[i]?.getD 0', '']
    bank = emit('Data', ['SunOptimalWindow'], data)
    rules_modules = []
    for start in range(0,len(rules),chunk):
        facts = [f'theorem rule{i} : valid {a} {b} ⟨{m},{r},nine{m},fiveSq{m}⟩ = true := by decide +kernel'
                 for i,(m,r) in enumerate(rules[start:start+chunk],start)]
        rules_modules.append(emit('Rules'+str(start//chunk),[bank],facts))
    blocks_modules = []
    for start in range(0,len(words),chunk):
        facts = [f'theorem block{i} : blockOK rules word {i} {z} = true := by decide +kernel'
                 for i in range(start,min(start+chunk,len(words)))]
        blocks_modules.append(emit('Blocks'+str(start//chunk),[bank],facts))

    def cases(count, prefix):
        return [f'  | {i} => exact {prefix}{i}' for i in range(count)] + [f'  | i+{count} => omega', '']

    end = [f'private theorem checkedRules (i : Fin rules.size) : valid {a} {b} rules[i]=true := by',
           '  obtain ⟨i,hi⟩ := i',f'  change i < {len(rules)} at hi','  match i with']
    end += cases(len(rules),'rule')
    end += [f'private theorem checkedBlocks (i : Fin 116) : blockOK rules word i {z}=true := by',
            '  obtain ⟨i,hi⟩ := i','  match i with']
    end += cases(116,'block')
    end += ['theorem complete_pair {n b d t : Nat} (hc : n%modulus=inputResidue) (hn : n%8=7)',
            f'    (hs : n={a}*9^b+{b}*25^d+t) (ht : t<limit) : ∃ x y : Nat, t=x^2+y^2 := by',
            '  have hm := gapMod hn hs',f'  have hz : t%8={z} := by omega',
            '  have entry := extract rules word hz ht (fun i hi => checkedBlocks ⟨i,hi⟩)',
            '  exact complete rules checkedRules hc hs entry','']
    emit('',rules_modules+blocks_modules,end)
    return modules


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path,help='output directory corresponding to lemmas/')
    parser.add_argument('--chunk-size',type=int,default=12)
    args=parser.parse_args()
    if args.chunk_size<=0: parser.error('chunk size must be positive')
    args.output.mkdir(parents=True,exist_ok=True)
    shapes=json.loads(Path(__file__).with_name('certificates.json').read_text())
    for row,name in zip(shapes,['SunOptimalPure','SunOptimalFirstEven','SunOptimalSecondEven'],strict=True):
        for module in generate(row,name,args.output,args.chunk_size): print(module)
