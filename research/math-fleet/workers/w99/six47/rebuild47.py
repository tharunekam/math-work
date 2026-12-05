from pathlib import Path
from sympy import isprime
import json,re,sys,hashlib
here=Path(__file__).resolve().parent
src=(here/'proofs/t.R1.H3.R3.H1.R1.H1.R1.H4.lean').read_text()
tab=json.loads((here/'budget47-table.json').read_text())
d=json.loads((here/'budget-47.json').read_text())
leaf=next((here/'candidate47/proofs').glob('*.lean')); end=leaf.read_text().split('theorem OMA.solution :')[-1]
top=leaf.read_text().splitlines()[0]
def exprIndex(pairs):
 if len(pairs)==1:return '.leaf '+pairs[0][1]
 m=len(pairs)//2
 return '(.fork '+str(pairs[m][0])+' ('+exprIndex(pairs[:m])+') ('+exprIndex(pairs[m:])+'))'
def mapF(data): # a balanced index using comparisons against checked factor keys
 if not data:return 'none'
 if len(data)==1:return '(if p == '+str(data[0][0])+' then some '+str(data[0][1])+' else none)'
 m=len(data)//2
 return '(if p < '+str(data[m][0])+' then '+mapF(data[:m])+' else '+mapF(data[m:])+')'
small=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
ex=tab['exceptions']
pseud=[(p,f) for p,f in ex if all(p%x for x in small) and all(pow(a,p-1,p)==1 for a in (2,3,5))]
src=src.replace('def findHint (p : ℕ)','def baseHint (p : ℕ)',1)
i=src.index('def frequencies')
src=src[:i]+'set_option maxRecDepth 8192 in\ndef extraJump (p : Nat) : Option Nat := '+mapF(ex)+'\n\ndef findHint (p : Nat) := '+(f'({mapF(pseud)} : Option Nat).orElse (fun _ => baseHint p)' if pseud else 'baseHint p')+'\n\n'+src[i:]
src=src.replace('else (findHint v).getD 0','else (extraJump v).getD ((findHint v).getD 0)',1).replace('let fs := divisors p 31 1','let fs := divisors p 30 1',1)
pages=tab['pages']; words=[]; prv=[]
for i,(w,n,pkt) in enumerate(pages):
 packed=int.from_bytes(bytes.fromhex(pkt),'little');words.extend([f'def v{i} : Nat := 0x{packed:x}',f'def q{i} : List Nat := eval% seedRows {n} 0 v{i} []'])
words.append('def ps : Array Nat := (['+','.join('q'+str(i) for i in range(len(pages)))+'].flatten.mergeSort (· ≤ ·)).toArray')
allp=sorted({p for w,k in d['requests'].items() for i in range(1,k+1) if (p:=(int(w)<<i)-1)==1 or isprime(p)})
jpages=[]
for i,lo in enumerate(range(0,len(allp),128)):
 hi=min(len(allp),lo+128);words.append(f'set_option maxRecDepth 32768 in\nset_option maxHeartbeats 10000000 in\ndef j{i} : JumpBook.Page := ⟨eval% tree ps 10 {lo} {hi}, by decide +kernel⟩');jpages.append((allp[lo],f'j{i}'))
words.append('def jumps : JumpBook.Index := '+exprIndex(jpages))
a=src.index('def v0 :=');b=src.index('\nend Seed',a)
src=src[:a]+'\n'.join(words)+'\n'+src[b:]
a=src.index('set_option maxRecDepth',src.index('theorem Index.valid (w : ℕ)'));b=src.index('\ndef pool (w : ℕ)',a);rp=[]
for i,(w,n,pkt) in enumerate(pages):
 rp.append(f'set_option maxRecDepth 32768 in\nset_option maxHeartbeats 9999999 in\ndef a{i} : GoodTree := ⟨eval% page {n} Seed.v{i}, by decide +kernel⟩')
rp.append('def ix : Index := '+exprIndex([(r[0],f'a{i}') for i,r in enumerate(pages)]))
src=src[:a]+'\n'.join(rp)+src[b:]
# Postorder groups from the exact new numerical traversal. Every cut is an explicit hypothesis closed below.
data=d['data'];groups=[];idx=0;cap=480
def consume():
 global idx
 i=idx;idx+=1;row=data[i];n=1;cuts=[]
 for _ in range(row[-1]):
  ch,childsize,childcuts=consume()
  if n+childsize>cap:
   ident=len(groups);groups.append((ch,childcuts));cuts.append(ident)
  else:n+=childsize;cuts+=childcuts
 return i,n,cuts
i,n,final=consume();assert idx==len(data);groups.append((0,final))
frag=[]
for z,(row,cs) in enumerate(groups):
 l,N,t,O,*_=data[row]
 F=f'ck{z}';L=f'cl{z}';P=f'part{z}';C=f'passed{z}';T=f'done{z}'
 frag.extend([f'def {F} : Key := ⟨{N},{t},{O}⟩',f'def {L} : List Key := [{",".join("ck"+str(a) for a in cs)}]',f'set_option maxRecDepth 131072 in\nnoncomputable def {P} : Market.Rebate.Parts := eval% proposeParts {F} {L}',f'set_option maxRecDepth 131072 in\nset_option maxHeartbeats 150000000 in\ntheorem {C} : Market.Rebate.Checked pool (cache {L}) {P} := verifyParts _ _'])
 cl='nilClosed'
 for x in reversed(cs):cl=f'(pushClosed done{x} {cl})'
 frag.append(f'theorem {T} : Dead {F}.N {F}.t {F}.O := stitch {F} {L} {P} {cl} {C}')
frag+=['theorem w99dead : Dead 48 26 [3,11,13,31,37,47] := done'+str(len(groups)-1),'end BudgetWalk.Literal']
src=src[:src.index('def k0_0 : Key')]+ '\n'.join(frag)+'\n\ntheorem OMA.solution :'+end
credit="/-!\n# Least remaining prime 47 in the six-factor-of-three case\n\nThe BudgetWalk proof and certificate checker are @kunyoungparkk's accepted work\nin proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.H1.R1.H4.lean,\nGit blob bdf744946c13d14286c669c21d63d893bddc930e on upstream 71ed1e657463c8d83954d5463c94febb69e277df.\nThe original author's credits and methodological description follow below.\nThis application to the distinct 37-present, least-prime-47 state, its\ndivisor tables, its search partition and its residual bridge are by @tharunekam.\nThe target reduction is by @jaredsaintaubin, with @sobrien032's cancellation. Historical desk notes 1064528 and 1064830 by @mkahugu identify the same 47-branch budget and the need for a generated certificate.\n-/\n"
src=top+'\n'+src.split('\n',1)[1];src=src.replace('import Mathlib.Tactic.Eval\n','import Mathlib.Tactic.Eval\n'+credit,1);leaf.write_text(src)
print('proof bytes',leaf.stat().st_size,'groups',len(groups),'total cuts',sum(len(a[1]) for a in groups),'pseudoprime overrides',len(pseud),hashlib.sha256(src.encode()).hexdigest())
