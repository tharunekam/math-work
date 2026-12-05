"""Generate separately checkable numeric pages and source-bound semantic links over the complete 204-cell LRAT."""
from pathlib import Path
import argparse,json,hashlib
p=argparse.ArgumentParser()
p.add_argument('cnf',type=Path);p.add_argument('proof',type=Path);p.add_argument('dir',type=Path)
p.add_argument('--size',type=int,default=64);p.add_argument('--first',type=int,default=0);p.add_argument('--pages',type=int,default=1)
q=p.parse_args();q.dir.mkdir(parents=True,exist_ok=True)
def refs():
    r=[]
    for d in range(1,204):
        for a in range(204):
            if a+2*d<204:r.append(f'redClause {a} {d} (by decide) (by decide)')
    for d in range(1,204):
        for a in range(204):
            if a+16*d<204:r.append(f'blueClause {a} {d} (by decide) (by decide)')
    for i in range(205):
        r.append(f'zeroClause {i}')
        for k in range(17):
            if i<k+1:r.append(f'rangeClause {i} {k+1} (by decide) (by decide)')
            r.append(f'monotoneClause {i} {k} (by decide)')
    for i in range(204):
        for k in range(17):
            for j in range(4):r.append(f'((changes {i} ⟨{k},by decide⟩)[{j}]?.getD (zeroClause 0))')
    r.append('capClause')
    for s in range(188):
        for k in range(17):r.append(f'rowCountClause {s} {k} (by decide) (by decide)')
    return r
geom=refs()
def codes(c):return sorted({2*(abs(v)-1)+int(v>0) for v in c})
def ls(a):return '['+','.join(map(str,a))+']'
def maskword(c):return 'bits '+ls(codes(c))
def arr(x):return '#[\n'+',\n'.join('  '+w for w in x)+'\n]'
with q.cnf.open() as f:
    header=f.readline();db={i:tuple(map(int,l.split()))[:-1] for i,l in enumerate(f,1)}
base=len(db);assert len(geom)==base==32414
ordinals={};buffer=[];index=0;manifest=[]
def emit(page,block):
    if not q.first<=page<q.first+q.pages:return
    prior=[];local=set()
    for g,hs in block:
        for h in hs:
            if h not in local:prior.append(h)
        local.add(g)
    prior=sorted(set(prior));mapping={g:i for i,g in enumerate(prior)}
    refsLocal=[]
    for g,hs in block:
        refsLocal.append([mapping[h] for h in hs]);mapping[g]=len(mapping)
    B,N=len(prior),len(block);last=B+N-1
    name=f'Page{page:04}';link=f'Link{page:04}';imports=set()
    src=['import StageBase','import PackedTable','',f'namespace Green17Stages.{name}',
         'open Green17PackedRup','open Green17Stage204','set_option maxHeartbeats 0','set_option maxRecDepth 100000','',
         'def initial : Array Nat := '+arr([maskword(db[g]) for g in prior]),'',
         'def results : Array Nat := '+arr([maskword(db[g]) for g,_ in block]),'',
         'def references : Array (List Nat) := '+arr([ls(hs) for hs in refsLocal]),'',
         'def before (i : Nat) := initial[i]?.getD 0','def resultAt (i : Nat) := results[i]?.getD 0',
         f'def value (i : Nat) := if i<{B} then before i else resultAt (i-{B})',
         f'def hints (i : Nat) := references[i-{B}]?.getD []','',
         f'theorem checks : (List.range\' {B} {N}).all (step value hints)=true := by decide +kernel','',
         'theorem outputs (v : Nat → Bool) (opp : ∀ j, v j=true → v (opposite j)=false)',
         f'    (given : ∀ i, i<{B} → Satisfied v (before i)) (j : Fin {N}) : Satisfied v (resultAt j.val) := by',
         f'  have old : ∀ i, i<{B} → Satisfied v (value i) := by intro i hi;simpa [value,hi] using given i hi',
         f'  have passed (i : Nat) (lo : {B}≤i) (hi : i≤{last}) : step value hints i=true := by',
         '    apply List.all_eq_true.mp checks i;apply List.mem_range\'_1.mpr;constructor <;> omega',
         f'  have out := through value hints {B} {last} v opp old passed ({B}+j.val) (by have := j.isLt; omega)',
         f'  simpa [value,show ¬ {B}+j.val<{B} by omega] using out','',
         '#print axioms checks','#print axioms outputs',f'end Green17Stages.{name}','']
    facts=[]
    for h in prior:
        if h<=base:facts.append('fromClause ('+geom[h-1]+')')
        else:
            earlier,j=divmod(ordinals[h],q.size);assert earlier<page
            imports.add(f'Link{earlier:04}');facts.append(f'Green17Stages.Link{earlier:04}.fact ⟨{j},by decide⟩')
    sem=[f'import {name}']+[f'import {m}' for m in sorted(imports)]+['',f'namespace Green17Stages.{link}',
         'open Green17Stage204 Green17Prefix204 Green17PackedRup','set_option maxHeartbeats 0','set_option maxRecDepth 100000','',
         'def incoming : Array Fact := '+arr(facts),'','def source (i : Nat) := incoming[i]?.getD fallback',
         f'theorem bound : (List.range {B}).all (fun i => Green17Stages.{name}.before i == (source i).value)=true := by decide +kernel','',
         f'def fact (j : Fin {N}) : Fact := ⟨Green17Stages.{name}.resultAt j.val,by',
         '  intro f model',
         f'  apply Green17Stages.{name}.outputs _ (truth_opposite (assignment f)) _ j',
         '  intro i hi;have eqn := List.all_eq_true.mp bound i (List.mem_range.mpr hi)',
         '  rw [beq_iff_eq.mp eqn];exact (source i).sound f model⟩','',
         '#print axioms bound','#print axioms fact']
    if not db[block[-1][0]]:
        sem+=['','theorem no_model (f : Nat → Bool) (m : LocalModel f) : False := by',
              f'  let endp : Fin {N} := ⟨{N-1},by decide⟩',
              f'  have empty : (fact endp).value = 0 := by decide +kernel',
              '  obtain ⟨b,lit,_⟩ := (fact endp).sound f m',
              '  rw [empty] at lit;simp at lit','#print axioms no_model']
    sem+=[f'end Green17Stages.{link}','']
    for mod,lines in ((name,src),(link,sem)):
        raw='\n'.join(lines);(q.dir/(mod+'.lean')).write_text(raw)
    m={'page':page,'steps':N,'previous_inputs':B,'hints':sum(map(len,refsLocal)),'first_global':block[0][0],'last_global':block[-1][0],'real_empty':not db[block[-1][0]],'predecessor_pages':sorted(imports)}
    manifest.append(m)
with q.proof.open() as f:
    for ordinal,l in enumerate(f):
        row=list(map(int,l.split()));g=row[0];cut=row.index(0,1);c=tuple(row[1:cut]);hs=row[cut+1:-1]
        assert g not in db and all(h in db for h in hs)
        db[g]=c;ordinals[g]=ordinal;buffer.append((g,hs))
        if len(buffer)==q.size:
            emit(index,buffer);index+=1;buffer=[]
            if index>=q.first+q.pages:break
    if buffer:emit(index,buffer)
(q.dir/'pages.json').write_text(json.dumps(manifest,indent=2)+'\n');print(manifest,flush=True)
