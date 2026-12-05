"""Produce ordinary Lean proofs excluding every sorted red position under true rank and AP constraints."""
import hashlib,json,sys
from pathlib import Path
N,K=83,5;out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
rules=[(1,17),(2,34),(3,51),(4,62),(5,73),(6,84),(7,93),(8,102),(9,115),(10,124),(11,133),(12,140)]
rules=[(b,w) for b,w in rules if b<=K and w<N]
rows=sorted((s+16*d,s,d) for d in range(1,(N-1)//16+1) for s in range(N-16*d))
head=f'Rank{N}';namespace=f'Green17Ranks{N}'
def ls(xs):return '['+','.join(map(str,xs))+']'
def write(m,body):(out/(m+'.lean')).write_text('\n'.join(body)+'\n')
rulelit='['+','.join(f'({b},{w})' for b,w in rules)+']'
known=[[66,51,37,32,15],[66,53,37,32,15],[66,53,43,32,15],[66,57,43,32,15],[67,50,39,25,16],[67,50,39,29,16],[67,50,45,29,16],[67,50,45,31,16]]
write(head+'Base',['import RankMatches',f'namespace {namespace}','open Green17RedRanks',f'abbrev Spec (f : Nat → Bool) := Model {N} {K} {rulelit} f',f'def known : List (List Nat) := {ls([ls(v) for v in known])}',f'def Blocked (f : Nat → Bool) : Prop := ∀ xs∈known, ¬Matches f {N} xs',f'end {namespace}'])
nodes=[]
def miss(xs,s,d):return all(not(s<=x<=s+16*d and (x-s)%d==0) for x in xs)
def emit(xs):
 i=len(xs)
 row=next(((u,s,d) for u,s,d in rows if miss(xs,s,d)),None)
 rs=' '.join(f'_r{j}' for j in range(i))
 arguments=' '.join(f'(_r{j} : Rank f {j} {x})' for j,x in enumerate(xs))
 points=ls(xs[::-1])
 body=[];labels=[]
 if i==K:
  if row is None:
   assert list(reversed(xs)) in known
   body=[f'  apply _blocked {points} (by decide +kernel)',f'  apply matches_of_covers m _cov','  intro p hp','  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp','  rcases hp with '+'|'.join('rfl' for _ in xs)]
   body+=[f'  · exact _r{j}.1' for j in reversed(range(i))]
  else:
   u,s,d=row;body=[f'  exact (final_missing m _cov {s} {d} (by decide) (by decide) (by decide +kernel)).elim']
 else:
  lo,loeq=0,'Nat.zero_le u';hi,hieq=N-1,'by omega'
  if i:
   lo=xs[-1]+1;loeq=f'pos_lt_of_rank_lt _r{i-1} ru (by decide)'
  if row and row[0]<hi:
   hi,s,d=row;hieq=f'before_missing m _cov ru {s} {d} (by decide) (by decide) (by decide +kernel)'
  for b,w in rules:
   h=f'(m.window {b} {w} (by decide))'
   j=i-b
   if j>=0 and xs[j]+w<hi:
    hi=xs[j]+w;hieq=f'gap {h} _r{j} ru hu (by decide)'
   if j==-1 and w-1<hi:
    hi=w-1;hieq=f'Nat.le_of_lt_succ (from_start {h} (by decide) ru (by decide))'
   if K-i==b and N-w>lo:
    lo=N-w;loeq=f'to_end (k := {K}) {h} (by decide) ru (by rw [m.total]) (by decide)'
  body=[f'  obtain ⟨u,hu,ru⟩ := exists_at f {N} {i} (by have eqn := m.total; omega)',f'  have low : {lo}≤u := {loeq}',f'  have high : u≤{hi} := {hieq}']
  if hi<lo:body+=['  omega']
  else:
   opts=list(range(lo,hi+1))
   if len(opts)==1:body += [f'  have e : u={lo} := by omega','  subst u'];indent='  '
   else:body += ['  have choices : '+' ∨ '.join(f'u={v}' for v in opts)+' := by omega','  rcases choices with '+'|'.join('e' for _ in opts)+' <;> subst u'];indent='  · '
   for v in opts:
    ap=next(((a,b) for a in range(i) for b in range(a+1,i) if xs[a]+v==2*xs[b]),None)
    if ap:
     a,b=ap;body.append(indent+f'exact m.free {xs[a]} {xs[b]-xs[a]} (by decide) (by decide) _r{a}.1 _r{b}.1 ru.1')
    else:
     child=emit(xs+[v]);labels.append(child);body.append(indent+f'exact node{child} m _blocked {rs} ru (push _cov ru)')
 number=len(nodes)
 decl=f'theorem node{number} {{f : Nat → Bool}} (m : Spec f) (_blocked : Blocked f) {arguments} (_cov : Covers f {i} {points}) : False := by'
 nodes.append((decl,body,labels));return number
root=emit([])
group=18
defs={};order=[]
for a in range(0,len(nodes),group):
 i=a//group;m=head+f'Part{i:04}';order.append(m)
 deps=sorted({h//group for _,_,children in nodes[a:a+group] for h in children if h//group!=i})
 lines=['import '+head+'Base']+['import '+head+f'Part{d:04}' for d in deps]+[f'namespace {namespace}','open Green17RedRanks','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
 for decl,body,_ in nodes[a:a+group]:lines += [decl]+body
 lines += [f'#print axioms node{min(a+group,len(nodes))-1}',f'end {namespace}'];write(m,lines)
write(head+'Close',['import '+order[-1],f'namespace {namespace}',f'theorem classify (f : Nat → Bool) (m : Spec f) : ∃ xs∈known, Green17RedRanks.Matches f 83 xs := by', '  by_contra no','  have blocked : Blocked f := fun xs hm exacts => no ⟨xs,hm,exacts⟩',f'  exact node{root} m blocked (Green17RedRanks.empty f)','#print axioms classify',f'end {namespace}'])
order=[head+'Base']+order+[head+'Close']
dig={m:hashlib.sha256((out/(m+'.lean')).read_bytes()).hexdigest() for m in order}
(out/(head+'-manifest.json')).write_text(json.dumps({'width':N,'cap':K,'minima':rules,'nodes':len(nodes),'order':order,'sha256':dig},indent=2)+'\n')
print(N,K,len(nodes),len(order),sum((out/(m+'.lean')).stat().st_size for m in order),flush=True)
