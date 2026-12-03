from __future__ import annotations
import csv
import hashlib
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

out=Path(__file__).resolve().parent
base=out.parent.parent
candidate=(out.parent/'Green14W315Gap112FoundationFixed.lean').read_text()
art=base/'green112-grind'
meta=json.loads((art/'ENCODING.json').read_text())
sha=lambda b: hashlib.sha256(b).hexdigest()
assert sha(candidate.encode())=='93ec348742c7aea489a8f4ff2717bf2ed04e10f34dec8e722bcbea95e9a1fea5'
assert int(re.search(r'private def board : Nat := (\d+)',candidate)[1])==218
assert int(re.search(r'private def stride : Nat := (\d+)',candidate)[1])==9
blank=int(re.search(r'private def blankMask : Nat := (0x[\da-f]+)',candidate)[1],16)
states={int(i):body for i,body in re.findall(r'^private def cutState(\d+) : State := (.*)$',candidate,re.M)}
chain=[]
cur=82
while cur:
    op,previous,site=re.fullmatch(r'(choose|erase) cutState(\d+) (\d+)',states[cur]).groups()
    chain.append((cur,op,int(site)));cur=int(previous)
assert states[0]=='initial'
chain.reverse()
initial=re.search(r'^private def initial : State := (.*)$',candidate,re.M)[1]
assert initial=='choose (choose (choose ⟨blankMask, 0, 0, 0, 0, 0⟩ 108) 112) 217'
board=set(range(218))
pt=lambda p: 1 << (9*p)
candidates={p for p in board if blank&pt(p)}
assert candidates==board-{109,110,111}
marks=set()
packed=[blank,0,0,0,0,0]
def pack(points): return sum(pt(p) for p in points)
def verify_masks():
    assert packed==[pack(candidates),pack(marks),pack(217-p for p in marks),pack(2*p for p in marks),
                    pack(p//2 for p in marks if p%2==0),pack(p//2 for p in marks if p%2==1)]
for step,op,p in [(None,'choose',p) for p in (108,112,217)]+chain:
    may,marked,reflected,doubled,even,odd=packed
    if op=='erase':
        candidates.discard(p)
        packed[0]=may^(may&pt(p))
    else:
        blocked=set()
        for q in marks:
            if q==p: continue
            blocked.update((2*q-p,2*p-q))
            if (q+p)%2==0: blocked.add((q+p)//2)
        candidates-=blocked
        candidates.add(p);marks.add(p)
        ban=((reflected << (18*p)) >> (9*217)) | (doubled >> (9*p)) | ((odd if p%2 else even) << (9*((p+1)//2)))
        packed=[(may^(may&ban))|pt(p),marked|pt(p),reflected|pt(217-p),doubled|pt(2*p),
            even if p%2 else even|pt(p//2),odd|pt(p//2) if p%2 else odd]
    verify_masks()
assert [int(x,16) for x in meta['states']]==packed
red={p for p in board if packed[3] & pt(2*p)}
blue=board-candidates
assert red==marks and len(red)==7 and len(blue)==40 and not red&blue
assert red=={38,69,77,87,108,112,217}
original_APs=[]
residual_witnesses=defaultdict(list)
satisfied=Counter()
for length,sign in ((3,-1),(15,1)):
    for first in range(218):
        for last in range(first+length-1,218,length-1):
            d=(last-first)//(length-1)
            assert d>0 and first+(length-1)*d==last
            row=tuple(range(first,last+1,d))
            assert len(row)==length
            original_APs.append((length,first,d))
            if any(p in (red if sign==1 else blue) for p in row):
                satisfied[length]+=1
                continue
            flexible=tuple(sign*(p+1) for p in row if p not in red|blue)
            key=frozenset(flexible)
            assert key
            residual_witnesses[key].append((length,first,d))
all_residual=set(residual_witnesses)
assert len(original_APs)==11772+1590 and len(all_residual)==7072
# Compute the unique inclusion-minimal residual set independent of input order.
minimal=set()
by_literal=defaultdict(set)
subsumption_witness={}
for clause in sorted(all_residual,key=lambda c:(len(c),sorted(c))):
    possible=set().union(*(by_literal[l] for l in clause))
    sub=next((c for c in possible if c<clause),None)
    if sub is None:
        minimal.add(clause)
        for l in clause: by_literal[l].add(clause)
    else:
        subsumption_witness[clause]=sub
assert len(minimal)==6260 and all(sub in minimal and sub<clause for clause,sub in subsumption_witness.items())
dimacs=(art/'cut82.cnf').read_text().splitlines()
assert dimacs[0]=='p cnf 218 6260'
cnf=[]
for line in dimacs[1:]:
    xs=list(map(int,line.split())); assert xs.pop()==0 and all(0<abs(x)<=218 for x in xs) and len(xs)==len(set(xs))
    cnf.append(frozenset(xs))
assert len(cnf)==len(set(cnf)) and set(cnf)==minimal

# Parse the actual emitted Lean expression, honoring parentheses, precedence and negation.
token_re=re.compile(r'\s*(?:(r\s+\d+)|([()∧∨¬]))')
def extract_expr(text,name,next_decl):
    prefix=f'private def {name} (r : Nat → Prop) : Prop :='
    begin=text.index(prefix)+len(prefix)
    part=text[begin:text.index(next_decl,begin)]
    return re.split(r'(?m)^set_option ',part,maxsplit=1)[0].strip()
def parse(text):
    tokens=[];at=0
    while at<len(text):
        m=token_re.match(text,at)
        assert m,(at,text[at:at+80])
        tokens.append(int(m[1].split()[1]) if m[1] else m[2]);at=m.end()
    i=0
    def unary():
        nonlocal i
        token=tokens[i];i+=1
        if token=='(':
            v=binary(0)
            assert tokens[i]==')';i+=1
            return v
        if token=='¬':return ('not',unary())
        assert isinstance(token,int),token
        return token
    def binary(p):
        nonlocal i
        x=unary()
        while i<len(tokens) and tokens[i] in ('∧','∨'):
            op=tokens[i];q=2 if op=='∧' else 1
            if q<p: break
            i+=1
            x=(op,x,binary(q+1))
        return x
    result=binary(0);assert i==len(tokens)
    return result
def flatten(op,tree):
    if isinstance(tree,tuple) and tree[0]==op:
        yield from flatten(op,tree[1]);yield from flatten(op,tree[2])
    else: yield tree
def decode_cnf(tree):
    rows=[]
    for clause in flatten('∧',tree):
        if isinstance(clause,tuple) and clause[0]=='not':
            points=list(flatten('∧',clause[1]));sign=-1
        else:
            points=list(flatten('∨',clause));sign=1
        assert all(isinstance(x,int) and x in board and x not in red|blue for x in points)
        assert len(points)==len(set(points))
        rows.append(frozenset(sign*(p+1) for p in points))
    return rows
source=(art/'Cut82Residual.lean').read_text()
assert 'private def residual (c : Nat → Bool) : Prop :=\n  core (fun p => c p = true) ∧ additional (fun p => c p = true)' in source
assert 'coreUnsat (fun p => c p = true) conditions.1' in source
core=decode_cnf(parse(extract_expr(source,'core','private theorem coreUnsat')))
extra=decode_cnf(parse(extract_expr(source,'additional','private def residual')))
assert len(core)==2624 and len(extra)==4448 and set(core)<=minimal
assert len(set(core+extra))==len(core)+len(extra) and set(core+extra)==all_residual
assert sha(source.encode())==meta['source_sha256'] and sha((art/'cut82.cnf').read_bytes())==meta['cnf_sha256']
outcomes={'cut':82,'candidate_sha256':sha(candidate.encode()),'residual_source_sha256':sha(source.encode()),
    'residual_source_bytes':len(source.encode()),'cnf_sha256':sha((art/'cut82.cnf').read_bytes()),
    'cut_chain':chain,'six_packed_masks_match_manifest':True,'fixed_red':sorted(red),'fixed_blue':sorted(blue),
    'undetermined_sites':len(board-red-blue),'color_polarity':'r p is red; the Bool interpretation is c p = true.',
    'source_counts':dict(Counter(x[0] for x in original_APs)),'already_satisfied_by_fixed_color':dict(satisfied),
    'distinct_residual_clauses':len(all_residual),'minimal_clauses':len(minimal),'discarded_strict_supersets':len(subsumption_witness),
    'core_size':len(core),'additional_size':len(extra),'core_is_subset_of_actual_original_residuals':True,
    'exact_lean_formula_parsed':True,
    'fixed_color_derivation':{'positive':'For a doubled bit at stride*(2*p), Compatible.double produces a HasRed q with stride*(2*p)=stride*(2*q). Cancel stride=9 and 2, so q=p.',
       'negative':'For p<218 and a missing candidates bit at stride*p, c p=true would supply HasRed c p, contradicting Compatible.possible.'},
    'direction':'Every compatible AP-free coloring satisfies every residual clause, hence also the core. Removing a subsumed superset preserves the conjunction because a retained subclause entails it. Proving any retained subset inconsistent suffices.',
    'scope':'The trial proves False from its residual formula if obtained by Lean. A kernel proof that arbitrary NoRedTriples, NoBlueRuns and Compatible cutState82 imply its selected clauses is an additional formalization step.',
    'kernel_run_by_auditor':False}
(out/'RESIDUAL_SOURCE_REVIEW.json').write_text(json.dumps(outcomes,indent=2)+'\n')
print('PASS',len(core),len(extra),len(minimal),len(all_residual),sorted(red),sorted(blue),sha(source.encode()))
