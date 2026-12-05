"""Render pivot-free, positive-hint resolution with indexed natural-number tables."""
from pathlib import Path
import json,gzip,sys,hashlib,importlib.util,time
from lex import build,CERT
Q=Path(__file__).resolve().parent; ROOT=Q.parents[2]
def load(name,p):
 spec=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
pack=load('w386_pack',ROOT/'new-run/signotope-siblings/H1/cert/pack.py')
direct=load('w386_direct',ROOT/'new-run/signotope/bridge/fast/pack2.py')
def table(name,vals,group):
 src='\n'.join('def '+name+str(i)+' : Array Nat := #['+','.join(hex(x) for x in vals[j:j+64])+']' for i,j in enumerate(range(0,len(vals),64)))+'\ndef '+name+'Read (i : Nat) : Nat := 0\n';return direct.pack_table(src,name,group)[0]+'\n'
def prep(mode):
 raw,_=build(mode);lines=raw.decode().splitlines();bn=int(lines[0].split()[-1]);db={i:tuple(map(int,l.split()[:-1])) for i,l in enumerate(lines[1:],1)};path=Q/(mode+'-optimized.lrat.gz');ls=[];hs=[];ins=set()
 with gzip.open(path,'rt') as f:
  for l in f:
   a=list(map(int,l.split()));z=a.index(0);i=a[0];db[i]=tuple(a[1:z]);ls.append(i);h=a[z+1:-1];ins.update(j for j in h if j<=bn);hs.append(h)
 ids=sorted(ins)+ls;d={j:k for k,j in enumerate(ids)};lits=[[2*(abs(x)-1)+int(x>0) for x in db[i]] for i in ids];hints=[[d[i] for i in h] for h in hs];return len(ins),ids,lits,hints
def emit(mode,save=True):
 n,ids,lit,hints=prep(mode);m=len(hints);z=[]
 opts={}
 for ord in (False,True):
  seq=[list(reversed(pack.reorder(lit[n+i],r,lit,n+i) if ord else r)) for i,r in enumerate(hints)];stream,base,rules,depth=pack.compress(seq);w=max(base+len(rules)-1,max(max(r) for r in stream)).bit_length();words=[pack.pack(row,w) for row in stream];pr=[a+(b<<w) for a,b in rules];tg=32;rt=table('reason',words,tg);pt=table('pair',pr,64);z.append((len(rt)+len(pt),ord,base,w,depth,rt,pt,max(map(len,stream))));opts[str(ord)]={'reason_table':len(rt),'dictionary_table':len(pt),'dictionary':len(pr),'tokens':sum(map(len,stream)),'depth':depth}
 cost,ord,base,w,depth,rt,pt,lim=min(z,key=lambda e:e[0]);btab=table('initial',[pack.pack(k,12) for k in lit[:n]],32);ns='W386Compact';prefix='import BitResolution\nnamespace '+ns+'\nopen W386Resolution\n';body=f'''def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else (x &&& ((1 <<< width)-1)) :: unpack width n (x >>> width)
def expand : Nat → Nat → List Nat → List Nat
  | 0, t, acc => t :: acc
  | n+1, t, acc => if t < {base} then t :: acc else
    let p := pairRead (t-{base})
    expand n (p &&& {(1<<w)-1}) (expand n (p >>> {w}) acc)
def hints (i : Nat) := (unpack {w} {lim} (reasonRead i)).foldr (expand {depth}) []
def baseClause (i : Nat) : Clause :=
  (unpack 12 5 (initialRead i)).foldl (fun c l =>
    let p := 1 <<< (l >>> 1)
    if l % 2 == 1 then ⟨c.pos ||| p,c.neg⟩ else ⟨c.pos,c.neg ||| p⟩) ⟨0,0⟩
def ctx : Input := ⟨{n},baseClause,hints⟩
''';source=prefix+btab+pt+rt+body+'end '+ns+'\n';rec={'mode':mode,'base':n,'learned':m,'ordered_for_dependency':ord,'hint_options':opts,'compressed_hint_bytes':cost,'literal_input_bytes':len(btab),'numeric_source_bytes':len(source.encode()),'numeric_sha256':hashlib.sha256(source.encode()).hexdigest()};print(rec,flush=True);(Q/(mode+'-resolution-data.json')).write_text(json.dumps(rec,indent=2)+'\n')
 if save:
  job=Q/('kernel-'+mode);job.mkdir(exist_ok=True);(job/'ResolutionData.lean').write_text(source)
  from backward import bits
  ref={}
  for k in [1,4,16,40,80,160,320,640,1200,m]:
   l=lit[n+k-1];cl=bits([(a//2+1)*(1 if a%2 else -1) for a in l]);ref[k]=cl
  (job/'expected.json').write_text(json.dumps(ref)+'\n');(job/'ids.json').write_text(json.dumps(ids[:n],separators=(',',':'))+'\n')
 return rec
if __name__=='__main__':emit(sys.argv[1],len(sys.argv)<3)

