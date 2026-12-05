"""Construct a proof for a configured 16-point joined-chain signotope leaf.

The geometric chain and bit-index lemmas are adapted from the public sibling
proof at lefttosolve2/open-math-agents PR 177692 (blob 3f0f3134f0b5d8bfdc6ad5ebfc51c77e001cfd15).
The clause validation, certificate packing, and ordinary RUP replay are specific to this proof.
"""
from argparse import ArgumentParser
from case_spec import CaseSpec
from pathlib import Path
from itertools import combinations
from math import comb
import hashlib
import json
WORK=Path(__file__).resolve().parent
TEMPLATE_SHA = '3f0f3134f0b5d8bfdc6ad5ebfc51c77e001cfd15'
TEMPLATE_FILE = 'proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1.H4.lean'
TEMPLATE_COMMIT = '7aef0e461ec16b0d73796db8759a35dec73cdb99'
def read_template(path):
    data = path.read_bytes()
    git_blob = b'blob ' + str(len(data)).encode() + b'\0' + data
    digest = hashlib.sha1(git_blob).hexdigest()
    if digest != TEMPLATE_SHA:
        raise ValueError(f'Public geometric template identity mismatch: {digest}')
    return data.decode('utf-8').splitlines()

def source_lines(template, lo, hi):
    return '\n'.join(template[lo-1:hi])+'\n'
def funcs(case):
    anchors = [anchor.key for anchor in case.anchors]
    quad=['abc','abd','acd','bcd']
    rules=[]
    for sub in combinations(quad,3):
        for sig in ((-1,1,-1),(1,-1,1)):
            rules.append(('pkt',list(zip(sub,sig)),['ab','bc','cd']))
    rules.extend([('m5',[(x,-1)for x in ['abc','bcd','cde']],['ab','bc','cd','de']),
                 ('m6',[(x,1)for x in ['abc','bcd','cde','def']],['ab','bc','cd','de','ef']),
                 ('j44',[('acd',-1),('cdb',-1),('aef',1),('efb',1)],['ac','cd','db','ae','ef','fb']),
                 ('j53',[('acb',-1),('ade',1),('def',1),('efb',1)],['ac','cb','ad','de','ef','fb'])])
    def term(t):return 'tri '+' '.join(z+'.val'for z in t)
    def make_mask(mask):return ' ||| '.join('pt ('+term(t)+')'for t in mask) or '0'
    defin=['private def rule (tag : Nat) (a b c d e f : P) : Clause :=','  match tag with']
    proof=['private theorem rule_sound (g : Table) (hp : Packet g) (hm5 : NoMono5 g) (hm6 : NoMono6 g)',
           '    (hj44 : NoJoined44 g) (hj53 : NoJoined53 g) (ha : Anchors g)',
           '    (tag : Nat) (a b c d e f : P) : Holds (val g) (rule tag a b c d e f) := by','  match tag with']
    for idx,(kind,terms,orders) in enumerate(rules):
        order=' ∧ '.join(x+' < '+y for x,y in orders)
        defin.append(f'  | {idx} => if {order} then ({make_mask([t for t,s in terms if s>0])}, {make_mask([t for t,s in terms if s<0])}) else tautClause')
        proof+= [f'  | {idx} =>','    simp only [rule]','    split','    · rename_i hs','      rcases hs with ⟨'+', '.join('h'+o for o in orders)+'⟩','      by_contra hh']
        for k,(t,sgn) in enumerate(terms):
            bad='false' if sgn>0 else 'true';at='Or.inl'if sgn>0 else'Or.inr'
            def order_proof(pair):
                if pair in orders:
                    return 'h'+pair
                for left in orders:
                    right=left[1]+pair[1]
                    if left[0]==pair[0] and right in orders:
                        return '(lt_trans h'+left+' h'+right+')'
                raise ValueError((kind,pair))
            mask_simp = 'simp' if sum(1 for _,sign in terms if sign==sgn)==1 else 'simp [Nat.testBit_or]'
            proof+=['      have h'+str(k)+' : g '+' '.join(t)+' = '+bad+' := by',
                    '        rw [← val_tri g '+' '.join(t)+' '+order_proof(t[:2])+' '+order_proof(t[1:])+']',
                    '        cases hv : val g ('+term(t)+')']
            badcase='        · exact (hh ⟨_, '+at+' ⟨by '+mask_simp+', hv⟩⟩).elim'
            proof+=['        · rfl',badcase] if sgn>0 else [badcase,'        · rfl']
        if kind=='pkt':
            proof+=['      rcases hp a b c d hab hbc hcd with hh|hh|hh <;> simp_all']
        else:
            name,n={'m5':('hm5',5),'m6':('hm6',6),'j44':('hj44',6),'j53':('hj53',6)}[kind]
            proof+=['      exact '+name+' '+' '.join('abcdef'[:n])+' '+' '.join('h'+o for o in orders)+' ⟨'+', '.join('h'+str(i)for i in range(len(terms)))+'⟩']
        proof+=['    · exact holds_taut _']
    for j,(a,b,c,sgn) in enumerate(anchors):
        t=f'pt (tri {a} {b} {c})'; pair=f'({t}, 0)'if sgn else f'(0, {t})'
        defin.append(f'  | {12+j} => {pair}')
        destructure = ('    have h0 := ha' if len(anchors) == 1 else '    rcases ha with ⟨' + ', '.join('h' + str(k) for k in range(len(anchors))) + '⟩')
        proof += [f'  | {12+j} =>', destructure,
                  f'    have hv := val_tri g {a} {b} {c} (by decide) (by decide)',
                  '    exact ⟨_, '+('Or.inl' if sgn else 'Or.inr')+f' ⟨by simp [rule], hv.trans h{j}⟩⟩']
    defin+=['  | _ => tautClause']
    proof += [f'  | _ + {12 + len(anchors)} => exact holds_taut _']
    return '\n'.join(defin+['']+proof)+'\n'
def preamble(template, case):
    return ('import ' + case.module + '\n' + source_lines(template, 2, 3) +
            f'\n/-! Finite Erdős–Szekeres signotope lemma. The reduction is due to {case.author}.\n'
            'The chain lemmas and colex index follow @bajisci’s public sibling proof in PR #177692.\n' +
            case.branch_description + ' -/\n\nnamespace ' + case.namespace + '\n' +
            source_lines(template, 13, 36) + 'private def Anchors (g : Table) : Prop :=\n  ' + case.anchor_type + '\n' +
            source_lines(template, 41, 193) + source_lines(template, 711, 716) + funcs(case) +
            (WORK/'checker.lean.in').read_text(encoding='utf-8'))


def endmatter(template, case):
    prior_proof = source_lines(template, 1639, len(template))
    start = prior_proof.index('  by_contra hnj\n')
    stop = prior_proof.index('  have hanc :', start)
    geometric_proof = prior_proof[start:stop]
    header = (f'open {case.namespace} in\n'
              f'theorem {case.declaration} : {case.target} := by\n'
              f'  classical\n  dsimp only [{case.target}]\n')
    adapter = ''.join('  ' + line + '\n' for line in case.adapter_lines)
    return (source_lines(template, 1362, 1386) + source_lines(template, 1519, 1636) +
            f'end {case.namespace}\n\n' + header + adapter + geometric_proof +
            '  exact core_false g hp hm5 hm6 hj44 hj53 ' + case.anchor_evidence + '\n')

def pack(values, width):
    return sum(x << (i*width) for i,x in enumerate(values))

def ttree(name,values):
    n=0
    pow8=8
    while pow8<len(values):
        n+=3;pow8*=8
    def go(v,height):
        if not v or not any(v): return 'z'
        if height==0:
            return '(l '+' '.join('0x'+format(i,'x') if i else '0' for i in v+[0]*(8-len(v)))+')'
        step=8**(height//3)
        return '(n '+' '.join(go(v[i*step:(i+1)*step],height-3)for i in range(8))+')'
    return 'set_option maxRecDepth 10000 in\nopen T8 in\nprivate def '+name+' : T8 := '+go(values,n)+'\n',n

def canonical_orig(rec, anchors):
    pts=rec['points'];lits=rec['lits'];kd=rec['kind']
    def var(q):return 1+comb(q[2],3)+comb(q[1],2)+q[0]
    if kd=='anchor':
        return ((12+anchors.index(tuple(pts)+(int(lits[0]>0),)))<<24)
    if kd=='packet':
        quad=list(combinations(pts,3)); sub=list(combinations(range(4),3)).index(tuple([var(x)for x in quad].index(abs(k))for k in lits)); tag=2*sub+int(lits[0]>0)
    else: tag={'mono5':8,'mono6':9,'join44':10,'join53':11}[kd]
    return (tag<<24)|sum(v<<(20-4*i)for i,v in enumerate(pts))

def make_data(data_dir, case):
    anchors = [anchor.key for anchor in case.anchors]
    orig=[json.loads(row)for row in (data_dir/'original_core.jsonl').read_text().splitlines()]
    labels=[canonical_orig(r, anchors) for r in orig]
    idx={q['id']:i for i,q in enumerate(orig)}; learned=[];hints=[];max_hint=0;max_lits=0
    for row in (data_dir/'trim.lrat').read_text().splitlines():
        x=[int(item)for item in row.split()];k=x.index(0); lits=x[1:k]; hs=x[k+1:-1]; assert all(z>0 for z in hs) and all(z in idx for z in hs)
        hints.append(pack([idx[a]+1 for a in hs],14));max_hint=max(max_hint,len(hs));max_lits=max(max_lits,len(lits));idx[x[0]]=len(orig)+len(learned)
        learned.append(pack([(abs(a)<<1)+int(a>0)for a in lits],11))
    assert learned[-1]==0 and max(idx.values())<16383
    output=['noncomputable section']; tree_lookup=[]
    for key,d in [('originalTable',labels),('learnedTable',learned),('hintTable',hints)]:
        tree,height=ttree(key,d);output.append(tree);tree_lookup.append(f'{key}.get {height}')
    output.extend(['private def original (i : Nat) := decodeRule (('+tree_lookup[0]+') i)',
                   f'private def learned (i : Nat) := decodeLearn {max_lits} (('+tree_lookup[1]+') i) (0,0)',
                   'private def hints := '+tree_lookup[2],
                   f'private abbrev batch := checkRows original learned hints {len(orig)} {max_hint}'])
    chunks=[];chunk=32
    for start in range(0,len(learned),chunk):
        count=min(chunk,len(learned)-start);chunks.append((start,count));output+=['set_option maxRecDepth 10000 in','set_option maxHeartbeats 8000000 in',f'private theorem row{start} : batch {count} {start} = true := by decide +kernel']
    output+=['private theorem core_false (g : Table) (hp : Packet g) (hm5 : NoMono5 g) (hm6 : NoMono6 g)',
             '    (hj44 : NoJoined44 g) (hj53 : NoJoined53 g) (ha : Anchors g) : False := by',
             '  have hinit : ∀ i, Holds (val g) (original i) := fun i => rule_sound g hp hm5 hm6 hj44 hj53 ha _ _ _ _ _ _ _',
             '  have start : ∀ i < 0, Holds (val g) (learned i) := fun i hi => (Nat.not_lt_zero _ hi).elim',
             f'  have step := rows_sound (v := val g) original learned hints {len(orig)} {max_hint} hinit']
    for j,(start,cnt)in enumerate(chunks):
        prev='start' if j==0 else 's'+str(chunks[j-1][0])
        output.append(f'  have s{start} := step {cnt} {start} {prev} row{start}')
    output +=[f'  have he := s{chunks[-1][0]} {len(learned)-1} (by decide)',
               f'  have hz : learned {len(learned)-1} = (0,0) := by decide +kernel',
               '  rw [hz] at he','  exact not_holds_empty _ he','end']
    return '\n'.join(output)+'\n'
def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--case', type=Path, required=True, help='JSON case specification')
    parser.add_argument('certificate', type=Path, nargs='?',
                        help='directory containing original_core.jsonl and trim.lrat')
    parser.add_argument('--template', type=Path, default=WORK / 'vendor' / Path(TEMPLATE_FILE).name,
                        help='exact sibling Lean source; its Git blob identity is checked')
    parser.add_argument('--output', type=Path, help='destination for the generated UTF-8 Lean file')
    parser.add_argument('--bridge', action='store_true', help='generate the standalone generic bridge')
    args = parser.parse_args()
    case = CaseSpec.load(args.case)
    template = read_template(args.template)
    text = preamble(template, case)
    if args.bridge:
        text = text.replace('import ' + case.module + '\n', '', 1) + f'\nend {case.namespace}\n'
        output = args.output or Path('Bridge.lean')
    else:
        if args.certificate is None:
            parser.error('a certificate directory is required to generate the full proof')
        text += make_data(args.certificate, case) + endmatter(template, case)
        output = args.output or Path(case.problem + '.lean')
    payload = text.encode('utf-8')
    output.write_bytes(payload)
    print(f'{hashlib.sha256(payload).hexdigest()}  {output} ({len(payload)} bytes)')


if __name__ == '__main__':
    main()
