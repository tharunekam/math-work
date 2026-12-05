"""Generate the 161 bounded finite-replay modules from the 107-signature certificate."""
import argparse
import hashlib
import json
from pathlib import Path


def selection(cases):
    if len(cases)==1:
        return '(fun _ => '+str(cases[0])+')'
    branches=' '.join('| '+str(i)+' => '+str(v) for i,v in enumerate(cases[:-1]))
    return '(fun i => match i.val with '+branches+' | _ => '+str(cases[-1])+')'


def number_list(values):
    return '['+', '.join(map(str,values))+']'


def render(record, filters):
    root,n=record['root'],record['sites']
    tests,positive=record['tests'],record['outcomes']
    lo,hi={6:(5470,5506),7:(5507,5520),8:(5521,5524)}[n]
    first=tests[0]['sites']
    other=[i for i in range(n) if i not in first]
    inverse=['.inl '+str(first.index(i)) if i in first else '.inr '+str(other.index(i)) for i in range(n)]
    name='SignatureReplay'+str(root)
    namespace='Erdos132.Coverage.'+name
    initial=int(filters[tests[0]['base']],16)
    allowed=[i for i in range(1024) if (initial>>i)&1]
    checks=['⟨'+selection(t['sites'])+', '+str(int(filters[t['base']],16))+'⟩' for t in tests[1:]]
    hits=[f"({item['profile']}, {item['word']})" for item in positive]
    lines=['module','public import SignatureStep','public section','namespace '+namespace,
        'open Erdos132.Coverage.Catalogue Erdos132.Coverage.SignatureRows Erdos132.Coverage.SignatureStep',
        'set_option maxHeartbeats 0','set_option maxRecDepth 32768',
        f'@[expose] def slots : Layout {n} {len(other)} := ⟨{selection(first)}, {selection(other)}, {selection(inverse)}⟩',
        f'@[expose] def first : List Nat := {number_list(allowed)}',
        f'@[expose] def tests : List (Test {n}) := ['+', '.join(checks)+']',
        '@[expose] def items : List (Nat × Nat) := ['+', '.join(hits)+']',
        'theorem slots_ok : slots.complete := by decide',
        'theorem replay_ok : check slots first tests (items.map Prod.fst) = true := by decide',
        *[f"theorem word{i} : good {n} (codes ({root} : Id)) {lo} {hi} {hit} = true := by decide" for i,hit in enumerate(hits)],
        f'theorem words_ok : items.all (good {n} (codes ({root} : Id)) {lo} {hi}) = true := by',
        '  simp only ['+', '.join(['items','List.all_nil','List.all_cons','Bool.true_and']+[f'word{i}' for i in range(len(hits))])+']',
        f'theorem classify (f : Fin {n} → Fin 4) (hin : encodeRow 5 (f ∘ slots.first) ∈ first)',
        '    (remaining : tests.all (passes f) = true) :',
        f'    ∃ (j : Id) (w : Nat), {lo} ≤ j.val ∧ j.val ≤ {hi} ∧ sites j = {n+1} ∧',
        f'      RootValid {n+1} {n} (codes ({root} : Id)) (encodeRow {n} f) (codes j) w :=',
        '  SignatureStep.sound items words_ok (SignatureRows.complete slots slots_ok first tests',
        '    (items.map Prod.fst) replay_ok f hin remaining)', 'end '+namespace,
        '#print axioms '+namespace+'.words_ok','#print axioms '+namespace+'.replay_ok','#print axioms '+namespace+'.classify']
    return name,'\n'.join(lines)+'\n'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--roots',nargs='+',type=int)
    a=parser.parse_args()
    data=json.loads(a.packet.read_text())
    a.output.mkdir(exist_ok=True,parents=True)
    chosen=set(a.roots or [r['root'] for r in data['records']])
    hashes={}
    sites={}
    for rec in data['records']:
        if rec['root'] not in chosen:
            continue
        name,text=render(rec,data['filters'])
        file=a.output/(name+'.lean');file.write_text(text)
        hashes[file.name]=hashlib.sha256(file.read_bytes()).hexdigest()
        sites[rec['root']]=rec['sites']
    if set(sites)!=chosen:
        raise ValueError('requested a root outside the partial-profile certificate')
    summary={'roots':sites,'source_sha256':hashes,'input_sha256':hashlib.sha256(a.packet.read_bytes()).hexdigest()}
    (a.output/'replay-manifest.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(len(hashes),'source modules generated')


if __name__=='__main__':
    main()
