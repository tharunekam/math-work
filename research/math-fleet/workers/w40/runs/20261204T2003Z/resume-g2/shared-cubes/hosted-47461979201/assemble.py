"""Assemble the 503 checked geometry objects, the remaining 1,047 certificates, and the exact upstream reduction."""
from pathlib import Path
import argparse,json,lzma,hashlib
p=argparse.ArgumentParser(description=__doc__)
for n in ['packet','out']:p.add_argument(n,type=Path)
a=p.parse_args();w=a.out.resolve();w.mkdir(exist_ok=True,parents=True)
base=a.packet/'shared-cubes';h=lambda b:hashlib.sha256(b).hexdigest()
checked=json.loads((base/'hosted-47461979201/verified.json').read_bytes());ids=sorted(map(int,checked['cases']))
assert len(ids)==503
s=lzma.decompress(next((a.packet/'occurrence-queue/serial-variant').glob('*.lean.xz')).read_bytes())
assert h(s)=='7e6e40f853c92e50fde340e5b1b89481c230213fb9398ea1b3d9142f278b0c6b'
source=s.decode();namespace='W40ProbeScope'
basic='''import ProbeBase
namespace W40ProbeScope
open W40Coloring W40Rules W40Reflection W40PairData W40FullPairs
abbrev Claim (i : Nat) : Prop := ∀ {h : Coloring}, Holds h (cube (left (record i))) →
  Holds (mirror h) (cube (right (record i))) → Target h
theorem cons {i : Nat} {xs : List Nat} (a : Claim i) (rest : ∀ j ∈ xs,Claim j) :
    ∀ j ∈ i::xs,Claim j := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl|more
  · exact @a
  · exact @rest j more
theorem merge {xs ys : List Nat} (a : ∀ j ∈ xs,Claim j) (b : ∀ j ∈ ys,Claim j) :
    ∀ j ∈ xs++ys,Claim j := by
  intro j mem
  rcases List.mem_append.mp mem with l|r
  · exact @a j l
  · exact @b j r
end W40ProbeScope
'''
(w/'ProbeScope.lean').write_text(basic)
outer='''import ProbeScope
namespace W40FullPairs
open W40Coloring W40Rules W40Reflection W40PairData
def Passed := ∀ i : Nat, i<1899 → W40ProbeScope.Claim i
theorem pair_target {i : Nat} (lo : i<1899) (all : Passed) {h : Coloring}
    (p : Holds h (cube (left (record i)))) (q : Holds (mirror h) (cube (right (record i)))) : Target h := all i lo p q
end W40FullPairs
'''
outer+=source[source.index('namespace W40FullCover'):source.index('theorem W40FullCover.exactTarget')]
(w/'ProbeOuter.lean').write_text(outer+'#print axioms W40FullCover.cover\n')
def nums(v):return '['+','.join(map(str,v))+']'
def merge(bs,op):
    if len(bs)==1:return bs[0]
    middle=len(bs)//2;a,b=merge(bs[:middle],op),merge(bs[middle:],op)
    return f'({a} ++ {b})' if op=='list' else f'(merge {a} {b})'
def table(name,pairs,imports):
    s=''.join('import '+m+'\n' for m in imports)+'namespace '+name+'\nopen W40ProbeScope\n'
    parts=[];proofs=[]
    for j in range(0,len(pairs),16):
        v=pairs[j:j+16];lst='xs'+str(j);th='valid'+str(j)
        s+=f'def {lst} : List Nat := '+nums([i for i,_ in v])+'\n'
        exp=''.join('(cons (@'+theorem+') ' for _,theorem in v)+'(fun _ h => nomatch h)'+')'*len(v)
        s+=f'theorem {th} : ∀ j ∈ {lst},Claim j := '+exp+'\n';parts.append(lst);proofs.append(th)
    s+='def selected := '+merge(parts,'list')+'\ntheorem verified : ∀ j ∈ selected,Claim j := '+merge(proofs,'proof')+'\nend '+name+'\n#print axioms '+name+'.verified\n'
    (w/(name+'.lean')).write_text(s)
table('Probe503',[(i,f'W40Probe{i}.target') for i in ids],['ProbeScope']+['Probe'+str(i) for i in ids])
def emit(i,ops):
    stages=[];pending=[]
    def flush():
        if pending:stages.append('.units '+nums(pending));pending.clear()
    for tag,lit,*ds in ops:
        if tag=='F':
            flush();stages.append(f'.forced {2*(abs(lit)-1)+int(lit>0)} '+nums(ds))
        elif tag=='X':pending.append(lit);flush()
        else:pending.extend(ds)
    return f'''def ops{i} : List Operation := [{','.join(stages)}]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def closed{i} : PLift ((evaluate rankedRow ops{i} (seed (given (cube (left (record {i}))) (cube (right (record {i})))))).isNone = true) := ⟨by decide +kernel⟩
theorem step{i} : W40ProbeScope.Claim {i} := fun hp hq => geometric closed{i}.down hp hq
'''
raw=lzma.decompress((base/'1550-pairs/proofs.json.xz').read_bytes());assert h(raw)=='4ef02d18452d8bae9100a318060d912d5b3b0fd91c032326580a750d51018920'
proofs=json.loads(raw)
prior=sorted(set(int(x[1:]) for x in proofs)-set(ids));assert len(prior)==1047
sizes=dict((int(n[1:]),cost) for n,cost,_ in json.loads((base/'1550-pairs/sizes.json').read_bytes()))
blocks=[[] for _ in range(64)];weights=[0]*64
for i in sorted(prior,key=lambda i:(-sizes[i],i)):
    j=min(range(len(blocks)),key=weights.__getitem__);blocks[j].append(i);weights[j]+=sizes[i]
others=[]
for j,ix in enumerate(blocks):
    mod='InheritedProbe'+str(j);others.append(mod)
    s='import ProbeScope\nnamespace '+mod+'\nopen W40ProbeRules W40GuardedRows W40PairData W40FullPairs\n'
    s+=''.join(emit(i,proofs['P'+str(i)]) for i in ix)+'end '+mod+'\n'
    s+=''.join(f'#print axioms {mod}.step{i}\n' for i in ix)
    (w/(mod+'.lean')).write_text(s)
pl=[(i,f'InheritedProbe{j}.step{i}') for j,ix in enumerate(blocks) for i in ix];assert len(pl)==1047
table('Probe1047',sorted(pl),['ProbeScope']+others)
def root(name,subset,others):
    residual=sorted(set(range(1899))-subset);k=len(residual)
    s='import ProbeOuter\nimport Probe503\n'+('import Probe1047\n' if others else '')+'namespace '+name+'\nopen W40ProbeScope W40Coloring W40Reflection W40PairData W40FullPairs\n'
    if others:
        s+='def known := Probe503.selected ++ Probe1047.selected\ntheorem known_ok : ∀ i ∈ known,Claim i := merge Probe503.verified Probe1047.verified\n'
    else:s+='def known := Probe503.selected\ntheorem known_ok : ∀ i ∈ known,Claim i := Probe503.verified\n'
    for j in range(0,k,32):s+=f'private def r{j} : List Nat := '+nums(residual[j:j+32])+'\n'
    s+='def pending := '+merge(['r'+str(j) for j in range(0,k,32)],'list')+'\n'
    s+=f'theorem count : pending.length = {k} := by decide +kernel\n'
    # All facts below are arithmetic list membership only. Split the coverage table
    # so that closed proof terms survive kernel evaluation with bounded memory.
    s+='def present (i : Nat) := known.contains i || pending.contains i\n'
    rnames=[];enames=[]
    for j in range(0,1899,32):
        nm='a'+str(j);pn='b'+str(j);rnames.append(nm);enames.append(pn)
        s+=f'def {nm} : List Nat := '+nums(range(j,min(1899,j+32)))+'\n'
        s+=f'set_option maxRecDepth 16384 in\nset_option maxHeartbeats 100000000 in\ndef {pn} : PLift ({nm}.all present = true) := ⟨by decide +kernel⟩\n'
    s+='theorem join {p : Nat → Bool} {a b : List Nat} (x : a.all p = true) (y : b.all p = true) : (a++b).all p = true := by rw [List.all_append,x,y]; rfl\n'
    s+='def caseIndices := '+merge(rnames,'list')+'\nset_option maxRecDepth 16384 in\ntheorem canonical : caseIndices = List.range 1899 := by decide +kernel\n'
    s+='theorem complete : caseIndices.all present = true := '+merge([n+'.down' for n in enames],'proof').replace('(merge ','(join ')+'\n'
    s+='''theorem sufficient (unfinished : ∀ i ∈ pending,Claim i) : W40FullPairs.Passed := by
  intro i hi
  have h := List.all_eq_true.mp complete i (by rw [canonical]; exact List.mem_range.mpr hi)
  rcases Bool.or_eq_true_iff.mp h with a|b
  · exact @known_ok i (List.contains_iff_mem.mp a)
  · exact @unfinished i (List.contains_iff_mem.mp b)
theorem cover (unfinished : ∀ i ∈ pending,Claim i) (h : Coloring) : Target h := W40FullCover.cover (sufficient unfinished) h
'''
    s+='end '+name+'\n#print axioms '+name+'.cover\n'
    (w/(name+'.lean')).write_text(s)
root('ProbeRemaining1396',set(ids),False);root('ProbeRemaining349',set(ids)|set(prior),True)
name=source.splitlines()[0].split()[1]
canonical='''import ProbeRemaining349
import IMPORT

/-! Link the checked 349-case residual to the original Erdős 107 reduction. -/

theorem W40Probed349.exactTarget (p : ∀ i ∈ ProbeRemaining349.pending,W40ProbeScope.Claim i) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := ProbeRemaining349.cover p
#print axioms W40Probed349.exactTarget
'''.replace('IMPORT',name)
(w/'ProbeCanonical.lean').write_text(canonical)
(w/'part-assignments.json').write_text(json.dumps(dict(checked503=ids,remaining349=sorted(set(range(1899))-set(prior)-set(ids)),partitions=blocks,weights=weights),separators=(',',':'))+'\n')
