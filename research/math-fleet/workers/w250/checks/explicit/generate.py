"""Generate an explicit Lean natural-deduction RUP proof from the exact submitted numeric tables."""
from pathlib import Path
import sys,re,hashlib,json
SOURCE_SHA='055b946d7683df21f39727fd8981c734e7470727df44a8aea4b8cd078373579e'
def generate(src,out):
    data=src.read_bytes()
    assert hashlib.sha256(data).hexdigest()==SOURCE_SHA
    s=data.decode().split('namespace W93Proof\n',1)[1].split('end W93Proof',1)[0]
    def table(pref):
        ns=[]
        for idx,raw in re.findall(r'^def '+pref+r'(\d+) : Array Nat := #\[(.*?)\]$',s,re.M):
            assert int(idx)==len(ns)
            ns.append([int(w,0) for w in raw.split(',')])
        return sum(ns,[])
    lit,reason,pairs=map(table,['lit','reason','pair'])
    assert len(lit)==9035 and len(reason)==3779
    def unroll(w,n,x):
        r=[]
        while n and x>1:
            r.append(x%(1<<w));x>>=w;n-=1
        assert x<=1
        return r
    def expand(n,t):
        if n==0 or t<9034:return [t]
        k=t-9034;p=pairs[k//16]>>(28*(k%16))
        return expand(n-1,p%16384)+expand(n-1,(p>>14)%16384)
    clauses=[unroll(11,23,x) for x in lit]
    hints=[sum([expand(9,t) for t in unroll(14,78,x)],[]) for x in reason]
    assert clauses[-1]==[] and len(clauses)-len(hints)==5256
    bits=['false','true']
    def fact(x,b):return 'v '+str(x)+' = '+bits[b]
    def clause_type(c):return ' → '.join([fact(l//2,1-l%2) for l in c]+['False'])
    def mod(n):return 'W250E'+str(n)
    def emit(name,deps,body):
        src='prelude\n'+''.join('import '+m+'\n' for m in deps)+'\nnamespace W250Explicit\n\n'+body+'\nend W250Explicit\n'
        (out/(name+'.lean')).write_text(src)
    out.mkdir(parents=True,exist_ok=True)
    emit('W250Bool',['Init.Omega'],'''theorem forceTrue {a : Bool} (h : a=false → False) : a=true := by
  cases a with
  | true => rfl
  | false => exact False.elim (h rfl)

theorem forceFalse {a : Bool} (h : a=true → False) : a=false := by
  cases a with
  | false => rfl
  | true => exact False.elim (h rfl)
''')
    base=[]
    for n,i in enumerate(range(0,5256,64)):
        name='W250Input'+str(n);base.append(name)
        emit(name,['W250Bool'],'structure B'+str(n)+' (v : Nat → Bool) : Prop where\n'+'\n'.join('  c'+str(j)+' : '+clause_type(clauses[j]) for j in range(i,min(i+64,5256)))+'\n')
    emit('W250Inputs',base,'structure Inputs (v : Nat → Bool) : Prop where\n'+'\n'.join('  b'+str(n)+' : B'+str(n)+' v' for n in range(len(base)))+'\n')
    mods=['W250Bool']+base+['W250Inputs'];uses=0;skipped=0
    for n,i in enumerate(range(5256,9035,28)):
        body=[]
        for r in range(i,min(i+28,9035)):
            c=clauses[r]
            a={l//2:(1-l%2,'a'+str(j)) for j,l in enumerate(c)}
            bind=''.join(' (a'+str(j)+' : '+fact(l//2,1-l%2)+')' for j,l in enumerate(c))
            rows=['theorem r'+str(r)+' (v : Nat → Bool) (b : Inputs v)'+bind+' : False :=']
            ended=False
            for k,j in enumerate(hints[r-5256]):
                assert j<r and not ended
                row=clauses[j]
                openlit=[l for l in row if l//2 not in a]
                if any(l//2 in a and a[l//2][0]==l%2 for l in row):
                    raise ValueError(('satisfied',r,j))
                assert len(openlit)<=1,(r,j,openlit)
                ref=(f'b.b{j//64}.c{j}' if j<5256 else f'r{j} v b')
                args=''.join(' '+(a[l//2][1] if l//2 in a else 'hc') for l in row)
                if not openlit:
                    rows.append('  '+ref+args);ended=True;uses+=1;break
                l,=openlit;var=l//2;bit=l%2
                name='t'+str(k)
                rows.append('  let '+name+' : '+fact(var,bit)+' := '+('forceTrue' if bit else 'forceFalse')+' (fun hc => '+ref+args+')')
                a[var]=(bit,name);uses+=1
            assert ended,(r,'no conflict')
            proof = '\n'.join(rows[1:])
            names = re.findall(r'\b[at][0-9]+\b', proof)
            unused_args = {f'a{j}' for j in range(len(c))} - set(names)
            if unused_args:
                rows[0] = re.sub(r'\ba[0-9]+\b', lambda m: '_'+m[0] if m[0] in unused_args else m[0], rows[0])
            for k in range(1,len(rows)-1):
                introduced = re.match(r'  let (t[0-9]+) :', rows[k])
                if introduced and names.count(introduced[1])==1:
                    rows[k] = rows[k].replace('let '+introduced[1]+' :','let _'+introduced[1]+' :',1)
            body.append('\n'.join(rows))
        name=mod(n);emit(name,[mods[-1]],'\n\n'.join(body)+'\n');mods.append(name)
    emit('W250NaturalUnsat',[mods[-1]],'theorem unsat (v : Nat → Bool) : ¬Inputs v := r9034 v\n\n#print axioms W250Explicit.unsat\n')
    mods.append('W250NaturalUnsat')
    record=dict(source_sha256=SOURCE_SHA,modules=mods,geometric_input_clauses=5256,learned_clauses=len(hints),decoded_hint_references=sum(map(len,hints)),used_hint_references=uses,physical_variables=len({l//2 for c in clauses for l in c}),lean_bytes=sum((out/(m+'.lean')).stat().st_size for m in mods))
    (out/'manifest.json').write_text(json.dumps(record,indent=2)+'\n');print({k:v for k,v in record.items() if k!='modules'})
if __name__=='__main__':generate(Path(sys.argv[1]),Path(sys.argv[2]))
