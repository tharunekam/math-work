"""Kernel-check every geometric premise of an optimized case, then fresh-import the universal conclusion."""
from hashlib import sha256
from pathlib import Path
import json,os,re,subprocess,sys,time
from render import HERE
from central_search import formula,SPLIT
from source_descriptors import TAGS,SCHEMES

RULE='''namespace W386Ground
open W40Rules W386Source W386Physical
def pointAt (c k : Nat) : Fin 16 := point (coord c k)
def rule (j : Nat) : W40Rules.Rule :=
  let t := j >>> 24
  let c := j &&& 16777215
  match t with
  | 0 =>
    let f := c >>> 3
    .packet (pointAt f 3) (pointAt f 2) (pointAt f 1) (pointAt f 0)
      ⟨(c >>> 1)%4,Nat.mod_lt _ (by decide)⟩ (decide (c%2=1))
'''
for k,(args,_) in enumerate(SCHEMES,1):
    RULE+='  | '+str(k)+' => .'+TAGS[k]+' '+' '.join(f'(pointAt c {j})' for j in reversed(range(len(args))))+'\n'
RULE+='''  | _ =>
    let f := c >>> 1
    .unit (pointAt f 2) (pointAt f 1) (pointAt f 0) (decide (c%2=1))
'''


def run(mode,compiler):
    case=int(mode[1]);lean=str(Path(compiler).resolve())
    _,_,_,_=formula(SPLIT,case)
    audit=json.loads((HERE/(mode+'-source-audit.json')).read_text())
    m=audit['geometric_rows'];source=(HERE/(mode+'-source-table.lean')).read_bytes()
    assert sha256(source).hexdigest()==audit['source_sha256']
    q=HERE/(mode+'-ground');q.mkdir(exist_ok=True);receipt=q/'verification.json'
    record={'mode':mode,'source_sha256':audit['source_sha256'],'components':{},'geometric_rows':m,'verdict':'incomplete'}
    graph=(HERE.parent/'opt-upstream').resolve()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join((str(q),str(HERE),str(graph))))
    fingerprint={str(x.name):sha256(x.read_bytes()).hexdigest() for x in
                 [Path(lean),HERE/'GeometrySound.olean',HERE/'PhysicalAtoms.olean',
                  HERE/'FiniteRules.olean',graph/'BitResolution.olean']}
    old=json.loads(receipt.read_text()) if receipt.exists() else {}
    cached=old.get('components',{}) if (old.get('source_sha256')==record['source_sha256']
          and old.get('dependencies',fingerprint)==fingerprint and old.get('mode')==mode) else {}
    record['dependencies']=fingerprint
    def write(name,s):
        dest=q/(name+'.lean')
        if not dest.exists() or dest.read_text()!=s:dest.write_text(s)
    def check(name,save=True):
        src=q/(name+'.lean');o=q/(name+'.olean')
        prev=cached.get(name,{})
        if save and prev.get('exit')==0 and prev.get('source_sha256')==sha256(src.read_bytes()).hexdigest() and o.is_file() and o.stat().st_size>0:
            digest=sha256(o.read_bytes()).hexdigest()
            if digest==prev.get('olean_sha256',digest) and prev.get('log_sha256')==sha256((q/(name+'.log')).read_bytes()).hexdigest():
                record['components'][name]={**prev,'olean_sha256':digest}
                return
        args=[lean,'-j1','-M','1360','-DmaxHeartbeats=0','-DmaxRecDepth=100000']
        if save:args+=['-o',o.name]
        start=time.monotonic();z=subprocess.run(args+[src.name],env=env,cwd=q,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (q/(name+'.log')).write_text(z.stdout)
        if z.returncode:raise RuntimeError((name,z.returncode,z.stdout[-1800:]))
        record['components'][name]={'source_sha256':sha256(src.read_bytes()).hexdigest(),
            'log_sha256':sha256(z.stdout.encode()).hexdigest(),'exit':0,'seconds':round(time.monotonic()-start,3)}
        if save:record['components'][name]['olean_sha256']=sha256(o.read_bytes()).hexdigest()
        tmp=receipt.with_suffix('.tmp')
        tmp.write_text(json.dumps(record,indent=2)+'\n');tmp.replace(receipt)
    (q/'GroundTable.lean').write_bytes(source);check('GroundTable')
    units,_,_,_=formula(SPLIT,case)
    serialized='['+','.join('((%d,%d,%d),%s)'%(a,b,c,str(t).lower()) for a,b,c,t in units)+']'
    base=RULE+'def units : List W40Rules.Unit := '+serialized+'\n'
    base+='''def checkAt (i : Nat) : Bool :=
  let d := descriptor i
  W386Geometry.correct W386Physical.atom units (rule d) (sourceLiterals d)
def Slice (a b : Nat) := ∀ i, a ≤ i → i < b → checkAt i = true
theorem checked {a n : Nat} (hx : ((List.range n).all fun k => checkAt (a+k)) = true) :
    Slice a (a+n) := by
  intro i lo hi
  have hm : i-a ∈ List.range n := List.mem_range.mpr (by omega)
  have eq := List.all_eq_true.mp hx (i-a) hm
  have add : a+(i-a)=i := by omega
  simpa only [add] using eq
theorem joint {a b c : Nat} (l : Slice a b) (r : Slice b c) : Slice a c := by
  intro i lo hi
  by_cases h : i<b
  · exact l i lo h
  · exact r i (Nat.le_of_not_lt h) hi
def certify (a n : Nat) (proof : ((List.range n).all fun k => checkAt (a+k)) = true := by decide +kernel) :
    PLift (Slice a (a+n)) := ⟨checked proof⟩
end W386Ground
'''
    write('GroundBase','import GroundTable\nimport GeometrySound\nimport PhysicalAtoms\n'+base);check('GroundBase')
    def joins(ts):
        if len(ts)==1:return ts[0]
        k=len(ts)//2;return '(joint '+joins(ts[:k])+' '+joins(ts[k:])+')'
    modules=[];names=[];shards=[]
    for a in range(0,m,128):
        sub='';terms=[];name='GroundPart'+str(a);modules.append(name)
        for j in range(a,min(a+128,m),16):
            block='s'+str(j);terms.append(block+'.down')
            sub+=f'def {block} := certify {j} {min(16,m-j)}\n'
        nm='part'+str(a);names.append(nm)
        sub+=f'theorem {nm} : Slice {a} {min(a+128,m)} := '+joins(terms)+'\n'
        shards.append(sub)
        write(name,'import GroundBase\nnamespace W386Ground\n'+sub+'end W386Ground\n');check(name)
        print(mode,'typed geometric premises',min(a+128,m),flush=True)
    end=f'''theorem geometric {{v : Nat → Prop}} {{g : W40Coloring.Coloring}}
    (agree : ∀ j, j < 1040 → (v j ↔ W386Physical.primitive g j = true))
    (hp : W40Coloring.Packet g) (hn : ¬ W40Coloring.Outcome g) (hu : W40Rules.UnitsHold g units)
    (i : Nat) (hi : i < {m}) : W386Resolution.Sat v (W386Geometry.maskOf (W386Source.sourceLiterals (W386Source.descriptor i))) :=
  W386Geometry.primitive agree hp hn hu ({joins(names)} i (Nat.zero_le i) hi)
'''
    write('GroundConclusion',''.join('import '+nm+'\n' for nm in modules)+'namespace W386Ground\n'+end+'end W386Ground\n')
    check('GroundConclusion');write('GroundFresh','import GroundConclusion\n#print axioms W386Ground.geometric\n');check('GroundFresh',False)
    log=(q/'GroundFresh.log').read_text();found=re.search(r"'W386Ground.geometric' depends on axioms: \[([^\]]*)\]",log)
    assert found and set(found[1].split(', '))<={'propext','Classical.choice','Quot.sound'}
    # The same bodies can be inlined in a single official submission without importing worker modules.
    inline=base+'namespace W386Ground\n'+''.join(shards)+end+'end W386Ground\n'
    record['axioms']=sorted(found[1].split(', '));record['verdict']='kernel_checked'
    record['inline_bytes']=len(inline.encode());record['inline_sha256']=sha256(inline.encode()).hexdigest()
    (q/'GroundInline.lean').write_text(inline)
    receipt.write_text(json.dumps(record,indent=2)+'\n')
    print(mode,'all geometric input semantics',m,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
