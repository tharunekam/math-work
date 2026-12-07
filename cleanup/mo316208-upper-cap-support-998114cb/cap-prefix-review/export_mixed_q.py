"""Export a single Lean candidate from a successful physical replay of the 48 Q paths."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
Q = ((10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12))
SEAMS = {(0,12),(4,8),(25,-17),(33,-9),(41,-1),(-10,18),(10,-2)}
ORDER = ('Subdivide','Lift48','Cover48','Path48','CapIdentities','ObjectiveCore','CapPoles',
         'CapAdapter','Raw48','Objective48','Prefix128','FiniteAssembly','QStatic','QCover',
         'QPath','QObjective','QOfficial','Prefix258')
PREFIX_HASH = 'c481fead4c0456f2860e1f51eb4fbbcf2b6e43ee4047e93da7f42493b6d9c1b7'
OFFICIAL_BLOB = 'ccbeb62b02bc08dac572c0ae55fe2260a2d369db'
MAX_BYTES = 524288

def check(condition, detail):
    if not condition:
        raise ValueError(detail)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def moves(z):
    r = z % 48
    if r == 46:
        threshold = -2
    elif r in (0,1,2,3,4,9,10,11,17):
        threshold = r + 48
    else:
        threshold = r
    return z >= threshold

def orbit(row, C, index):
    t, m, n = 22 + index % 8, 2 + index // 8, C + 38 + index
    check((row['n'], row['t'], row['m']) == (n,t,m), f'wrong phase/spin for {n}')
    labels = row.get('path', row.get('permutation'))
    check(isinstance(labels,list) and all(type(v) is int for v in labels)
          and sorted(labels) == list(range(1,n+1)), f'invalid permutation for {n}')
    check((row['source'], row['sink']) == (labels[0],labels[-1]), f'endpoints differ for {n}')
    check(sum((Fraction(1,x*x-y*y) for x,y in zip(labels,labels[1:])), Fraction())==0,
          f'nonzero exact cost for {n}')
    word = [v-t for v in labels]
    edges = list(zip(word,word[1:]))
    bulk = Counter((x+8*j,y+8*j) for j in range(m+1) for x,y in Q)
    caps = []
    for edge in edges:
        if bulk[edge] > 0:
            bulk[edge] -= 1
        else:
            caps.append(edge)
    check(not any(bulk.values()), f'path missing required Q bulk edges for {n}')
    check(all(edge not in SEAMS for edge in caps), f'cap overlaps a Q seam for {n}')
    # Mirrors Q.poleEdge and Q.constPart using the relative Q threshold, including low-low caps.
    fixed, poles = Fraction(), defaultdict(Fraction)
    for x,y in caps:
        a,b = t+x,t+y
        if moves(x) and moves(y):
            u,v = n-a,n-b
            poles[Fraction(u+v,2)] += Fraction(1,2*(v-u))
        elif moves(x) or moves(y):
            lo,hi = (b,a) if moves(x) else (a,b)
            check(0 < lo < hi, f'invalid mixed denominator for {n}')
            u = n-hi
            weight = Fraction(1 if moves(x) else -1, 2*lo)
            poles[u+lo] += weight
            poles[u-lo] -= weight
        else:
            fixed += Fraction(1,a*a-b*b)
    check(fixed==0 and not any(poles.values()), f'Q relocation cost depends on orbit step for {n}')
    return (t,m-2,caps,word)

def submission_commands(lines):
    """Retain proof bodies and turn each archived numeric limit into a declaration-local option."""
    output = []
    limits = {}
    for line in lines:
        if line.startswith('#print axioms '):
            continue
        if line.startswith('set_option '):
            match = re.fullmatch(r'set_option (maxRecDepth|maxHeartbeats) ([0-9]+)', line)
            check(match is not None, 'unexpected archived Lean option')
            limits[match[1]] = match[2]
            continue
        if re.match(r'^(?:(?:noncomputable|private|protected) )*(?:def|abbrev|theorem|lemma|inductive|structure|example)\b', line):
            output.extend(f'set_option {name} {value} in' for name, value in limits.items())
        # A declaration-local scope may intervene between documentation and the declaration.
        output.append(line.replace('/--', '/-', 1) if line.startswith('/--') else line)
    return output

def canonical_sources(start):
    manifest_bytes = (HERE/'module-sources.json').read_bytes()
    check(digest(manifest_bytes)=='8b289e8ed8f95988b3f5587a816aef06a98b39e30c527c5a3393bc60d55a14d8','archived module inventory changed')
    manifest = json.loads(manifest_bytes)
    digests = {d['file']:d['sha256'] for d in manifest}
    pinned_statement = (HERE/'evidence/S_mo_316208.lean').read_bytes()
    blob = hashlib.sha1(b'blob '+str(len(pinned_statement)).encode()+b'\0'+pinned_statement).hexdigest()
    check(blob==OFFICIAL_BLOB,'registered statement mismatch')
    imports = ['OMAStatements.S_mo_316208','Mathlib.Tactic.IntervalCases']
    sections = []
    for name in ORDER:
        if name == 'Prefix258' and start <= 129:
            continue
        file = name+'.lean'
        source = (HERE/('evidence' if name=='Prefix258' else 'modules')/file).read_bytes()
        wanted = PREFIX_HASH if name=='Prefix258' else digests[file]
        check(digest(source)==wanted, f'source digest for {name}')
        body = []
        for line in source.decode().splitlines():
            if line.startswith('import '):
                imported = line[len('import '):].strip()
                # The registered module already imports Mathlib, which includes Std and Lean.
                if imported in ('Lean', 'Std'):
                    continue
                if imported not in ORDER and imported not in imports:
                    imports.append(imported)
                elif imported in ORDER:
                    check(ORDER.index(imported)<ORDER.index(name),f'dependency order for {name}')
            else:
                body.append(line)
        sections.append(f'/- {file}, SHA-256 {wanted} -/\nsection\n'+'\n'.join(submission_commands(body))+'\nend')
    return '\n'.join('import '+module for module in imports)+'\n\n'+'\n\n'.join(sections)+'\n'

def integers(values):
    return '['+','.join(map(str,values))+']'

def generated(start, records):
    code=['namespace MO316208MixedQ','open MO316208Lift','set_option maxRecDepth 131072',
          'set_option maxHeartbeats 200000000', '']
    for r,(t,extra,caps,path) in enumerate(records):
        name=f'orbit{r}'
        pairs='['+','.join(f'({x},{y})' for x,y in caps)+']'
        code.extend([f'def {name} : RawOrbit := ⟨{t},{extra},{pairs},{path[0]},{integers(path[1:])}⟩',
                     f'theorem check{r} : Q.checkOrbit {start+r} {name} = true := by decide +kernel',''])
    code+=['def records (r : Fin 48) : RawOrbit :=','  match r.val with']
    code += [f'  | {r} => orbit{r}' for r in range(47)] + ['  | _ => orbit47','']
    code += ['theorem checked (r : Fin 48) :',
             f'    Q.checkOrbit ({start} + r.val) (records r) = true := by',
             '  obtain ⟨r, hr⟩ := r','  interval_cases r <;> first']
    code += [f'  | exact check{r}' for r in range(48)]
    orbit_code = submission_commands(code)
    rest_proof = '    omega' if start <= 129 else '    exact MO316208Prefix258.finite_8_257 n (by omega) (by omega)'
    orbit_code += ['', 'end MO316208MixedQ','',
             'theorem OMA.solution : type_of% @OMA.S_mo_316208.main := by',
             f'  apply MO316208Lift.Q.objective_after_128 (start := {start}) MO316208MixedQ.records',
             '  · intro n hn hs',
             rest_proof,
             '  · apply List.all_eq_true.mpr',
             '    intro r _',
             '    exact MO316208MixedQ.checked r','']
    return '\n'.join(orbit_code)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('replay',type=Path,help='successful fixed-map or allowed-map replay JSON with actual paths')
    parser.add_argument('--out',required=True,type=Path,help='new output file for proofs/mo-316208.lean')
    args = parser.parse_args()
    replay_bytes=args.replay.read_bytes()
    data=json.loads(replay_bytes)
    C=data['C']
    check(type(C) is int and 26<=C<=220,'expected 26 <= C <= 220 for the proven prefix')
    rows=data.get('finite_orbits',data.get('permutations'))
    check(isinstance(rows,list) and len(rows)==48,'48 actual permutation rows required')
    by_size={r['n']:r for r in rows}
    start=C+38
    check(set(by_size)==set(range(start,start+48)),'missing or duplicate base size')
    records=[orbit(by_size[n],C,n-start) for n in range(start,start+48)]
    sources=canonical_sources(start)
    attribution=('/- Sun’s permutation problem (2018), registered formalization by @jagraj28.\n'
                 'The 48-step Q construction is W09’s. The finite paths build on the work of W09 and @romius.\n'
                 + ('The prefix through 257 is due to W04.\n' if start>129 else '')
                 + 'The concrete cap data are from the supplied replay. -/\n')
    out=(attribution+sources+'\n'+generated(start,records)).encode()
    check(len(out)<=MAX_BYTES,'one-file checker size limit exceeded')
    check(not re.search(rb'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',out),'forbidden proof construct')
    with args.out.open('xb') as handle:
        handle.write(out)
    print(json.dumps({'candidate_sha256':digest(out),'bytes':len(out),'C':C,'start':start,
                      'extended_prefix_included': start > 129,
                      'base_count':48,'replay_sha256':digest(replay_bytes),
                      'candidate_lean_checked':False,'official_checker_run':False,'full_root_accepted':False}))

if __name__=='__main__':
    main()
