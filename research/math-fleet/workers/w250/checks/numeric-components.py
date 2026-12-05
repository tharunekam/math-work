"""Check the unchanged numeric declarations of the submission in dependency-ordered Lean modules."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
source=Path(sys.argv[1]);out=Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
lean=os.environ['W250_LEAN'];core=os.environ['W250_CORE']
env={**os.environ,'LEAN_PATH':str(out)+':'+core}
data=source.read_bytes()
if hashlib.sha256(data).hexdigest()!='055b946d7683df21f39727fd8981c734e7470727df44a8aea4b8cd078373579e':raise ValueError('source')
whole=data.decode()
def compile(name,text,audits=()):
    file=out/(name+'.lean');log=out/(name+'.log');receipt=out/(name+'.json');obj=out/(name+'.olean')
    text+=''.join('\n#print axioms '+x+'\n' for x in audits)
    if receipt.exists() and file.exists() and file.read_text()==text and obj.exists() and json.loads(receipt.read_text())['accepted']:return
    file.write_text(text)
    cmd=[lean,'-j1','-M650','-DwarningAsError=true','--json','--root=.','-o',obj.name,file.name]
    start=time.monotonic()
    with log.open('wb') as f: p=subprocess.run(cmd,cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT)
    raw=log.read_bytes();msgs=[json.loads(x) for x in raw.splitlines() if x.startswith(b'{')]
    diag=[x['data'] for x in msgs if x['severity'] in ('error','warning')]
    ax={}
    for x in msgs:
        m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",x['data'],re.S)
        if m:ax[m[1]]=(m[2] or '').split(', ') if m[2] else []
    accepted=p.returncode==0 and obj.exists() and not diag and set(ax)==set(audits) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in ax.values())
    rec=dict(source_bytes_sha256=hashlib.sha256(data).hexdigest(),module=name,command=cmd,module_sha256=hashlib.sha256(file.read_bytes()).hexdigest(),log_sha256=hashlib.sha256(raw).hexdigest(),accepted=accepted,exit=p.returncode,diagnostics=diag,axioms=ax,seconds=round(time.monotonic()-start,3))
    if accepted:rec['olean_sha256']=hashlib.sha256(obj.read_bytes()).hexdigest()
    receipt.write_text(json.dumps(rec,indent=2)+'\n');print(name,accepted,p.returncode,rec['seconds'],diag[:1],flush=True)
    if not accepted:raise SystemExit(1)
def head(imports):return 'prelude\n'+''.join('import '+x+'\n' for x in imports)+'\n'
def wrapped(b):return 'namespace W93Proof\n'+b+'\nend W93Proof\n'
rup=whole[whole.index('namespace W93Rup'):whole.index('end W93Rup')+len('end W93Rup')]
compile('W250Rup',head(['Init.Data.Nat.Bitwise.Lemmas','Init.Data.List.Lemmas','Init.Omega'])+rup+'\n',['W93Rup.replay'])
s=whole[whole.index('namespace W93Proof')+len('namespace W93Proof'):whole.index('end W93Proof')]
first=s.index('def litRead'); dataPart=s[:first]
pat=re.compile(r'^def (?:lit|reason|pair)\d+ : Array Nat := .*$',re.M)
defs=pat.findall(dataPart)
reads='\n'.join(re.findall(r'^def (?:reason|pair|lit)Read .*$',s,re.M))
defs=pat.findall(s)
assert len(defs)==106 and len(reads.splitlines())==3
pages=[]
for i in range(0,len(defs),4):
    m='W250Page'+str(i//4);pages.append(m)
    compile(m,head(['Init.Data.Array.Basic','Init.NotationExtra'])+wrapped('\n'.join(defs[i:i+4])))
a=s.index('def unroll');b=s.index('set_option maxRecDepth')
compile('W250Numeric',head(['W250Rup','Init.Data.List.Nat.Range']+pages)+wrapped(reads+'\n'+s[a:b]),['W93Proof.sliceOfCheck','W93Proof.joinSlices'])
end=s.index('theorem span');sections=re.findall(r'set_option maxRecDepth.*?def slice\d+ :[^\n]+',s[b:end],re.S)
assert len(sections)==158
slices=[]
for i,sect in enumerate(sections):
    m='W250Slice'+str(i);slices.append(m)
    name=re.search(r'def (slice\d+) ',sect)[1]
    compile(m,head(['W250Numeric'])+wrapped(sect),['W93Proof.'+name])
compile('W250Unsat',head(['W250Numeric']+slices)+wrapped(s[end:]),['W93Proof.unsat'])
