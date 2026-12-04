#!/usr/bin/env python3
"""Extract the shared terminal templates from exact saved clauses and emit Lean."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SHA = lambda data: hashlib.sha256(data).hexdigest()

def get_rows():
    cnf = (ROOT/'c3333-direct-rup-witnesses/base.cnf').read_bytes()
    assert SHA(cnf) in {'b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de',
                        'b25a92d87681181f5fe6658f9eacc64efd7fd1280ef8e2c8a7dba06022a74906'}
    rows = cnf.splitlines()
    assert SHA(b'p cnf 11258 75228\n'+b'\n'.join(rows[1:75229])+b'\n') == 'b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de'
    slots = [json.loads(l) for l in (ROOT/'c3333-counter-template-certificate-v1/slots.jsonl').read_bytes().splitlines()]
    shapes, ranges = {}, {}
    for slot in slots:
        family = slot['template']; _, lastgate, end = slot['rows']; outputs = slot['outputs']
        assert len(set(outputs)) == len(outputs) == {'axis':6, 'area':7}[family]
        shape = []
        for literal_row in rows[lastgate+1:end+1]:
            lits = list(map(int, literal_row.split()))
            assert lits.pop() == 0 and len(lits) == {'axis':1,'area':7}[family]
            shape.append([(outputs.index(abs(k)), k>0) for k in lits])
        assert shape == shapes.setdefault(family,shape)
        ranges[slot['label']] = [lastgate+1,end]
    assert len(shapes['axis']) == 6 and len(shapes['area']) == 102
    assert sum(b-a+1 for a,b in ranges.values()) == 504 and len(ranges) == 20
    for family,w in [('area',7),('axis',6)]:
        for n in range(2**w):
            value = all(any(bool(n & (1<<i)) == p for i,p in row) for row in shapes[family])
            assert value == ((n%5==1) if family=='area' else n==25)
    return shapes,ranges

def module(family, width, rows):
    w = str(width)
    literals = ',\n    '.join('['+', '.join(f'({i}, {str(p).lower()})' for i,p in row)+']' for row in rows)
    names = ' '.join(f'b{i}' for i in range(width))
    vector = '!['+', '.join(f'b{i}' for i in range(width))+']'
    actual = '!['+', '.join(f'a {i}' for i in range(width))+']'
    applied = ' '.join(f'(a {i})' for i in range(width))
    word = ' + '.join(('' if i==0 else f'{1<<i} * ')+f'CounterGatesReview.bit (a {i})' for i in range(width))
    pred = ' % 5 = 1' if family=='area' else ' = 25'
    return f'''def {family}Terminal : CNF (Fin {w}) :=
  ⟨#[
    {literals}
  ]⟩

def {family}Word (a : Fin {w} → Bool) : ℕ := {word}

private theorem {family}_table : ∀ {names} : Bool,
    {family}Terminal.eval {vector} = true ↔ {family}Word {vector}{pred} := by
  decide +kernel

theorem {family}_terminal_iff (a : Fin {w} → Bool) :
    {family}Terminal.eval a = true ↔ {family}Word a{pred} := by
  have same : ({actual} : Fin {w} → Bool) = a := by
    funext i
    fin_cases i <;> rfl
  simpa only [same] using {family}_table {applied}

theorem {family}_substitution_iff {{α : Type u}} (f : Fin {w} → Signed α) (a : α → Bool) :
    (substituteCNF f {family}Terminal).eval a = true ↔
      {family}Word (fun i => literalValue a (f i)){pred} := by
  rw [substituteCNF_eval]
  exact {family}_terminal_iff _
'''

def main():
    shapes,ranges = get_rows()
    out = 'import SignedGateAssembly35Review\n\nopen Std.Sat\n\nnamespace Packing35.CounterTerminalsReview\n\nopen SignedGateAssemblyReview\nuniverse u\n\n'
    out += '\n'.join(module(k,w,shapes[k]) for k,w in [('area',7),('axis',6)])
    out += '\n'+'\n'.join('#print axioms '+k+suffix for k in ('area','axis') for suffix in ('_terminal_iff','_substitution_iff'))+'\n\nend Packing35.CounterTerminalsReview\n'
    target = HERE/'CounterTerminals35Review.lean'
    if target.exists(): assert target.read_text()==out
    else: target.write_text(out)
    print(json.dumps({'source_sha256':SHA(out.encode()),'source_bytes':len(out.encode()),
                      'rows_checked':504,'terminal_words_per_template':{'area':128,'axis':64},
                      'slot_ranges':ranges,'source_generated_from_saved_clauses':True,'kernel_checked':False},indent=2))

if __name__=='__main__':
    main()
