"""Join small native geometric checks into blocks with eight independent kernel obligations."""
from pathlib import Path
from hashlib import sha256
import json,sys,os,re,subprocess
from render import HERE

def joined(parts):
    if len(parts)==1:return parts[0]
    k=len(parts)//2
    return '(joint '+joined(parts[:k])+' '+joined(parts[k:])+')'


def materialize(mode):
    root=HERE/(mode+'-ground')
    ground=(root/'GroundBase.lean').read_text()
    ground=ground[ground.index('namespace W386Ground'):ground.rindex('end W386Ground')]
    total=json.loads((HERE/(mode+'-source-audit.json')).read_text())['geometric_rows']
    helper='def block128 (a : Nat)\n'
    terms=[]
    for k in range(8):
        start='a' if k==0 else f'(a+{16*k})'
        helper+=f'    (h{k} : ((List.range 16).all fun j => checkAt ({start}+j)) = true := by decide +kernel)\n'
        terms.append(f'(checked (a := {start}) (n := 16) h{k})')
    helper+='    : PLift (Slice a (a+128)) := ⟨'+joined(terms)+'⟩\n'
    decls=[];summands=[]
    for a in range(0,total,128):
        k=min(128,total-a);nm=f'p{a}'
        if k==128:
            decls.append(f'def {nm} := block128 {a}')
            summands.append(nm+'.down')
        else:
            for j in range(a,total,16):
                nm=f'p{j}'
                decls.append(f'def {nm} := certify {j} {min(16,total-j)}')
                summands.append(nm+'.down')
    text=ground+helper+'\n'.join(decls)+'\n'+f'''theorem geometric {{v : Nat → Prop}} {{g : W40Coloring.Coloring}}
    (agree : ∀ j, j < 1040 → (v j ↔ W386Physical.primitive g j = true))
    (hp : W40Coloring.Packet g) (hn : ¬ W40Coloring.Outcome g) (hu : W40Rules.UnitsHold g units)
    (i : Nat) (hi : i < {total}) : W386Resolution.Sat v (W386Geometry.maskOf (W386Source.sourceLiterals (W386Source.descriptor i))) :=
  W386Geometry.primitive agree hp hn hu ({joined(summands)} i (Nat.zero_le i) hi)
end W386Ground
'''
    target=root/'GroundCompact.lean';target.write_text(text)
    return helper,decls,text,root


if __name__=='__main__':
    mode=sys.argv[1];binary=str(Path(sys.argv[2]).resolve())
    helper,decls,text,root=materialize(mode)
    sample='import GroundBase\nnamespace W386Ground\n'+helper+decls[0]+'\nend W386Ground\n#print axioms W386Ground.'+decls[0].split()[1]+'\n'
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[root,HERE,HERE.parent/'opt-upstream'])))
    r=subprocess.run([binary,'-j1','-M','1400','-DmaxHeartbeats=0','-DmaxRecDepth=100000','--stdin'],
                     input=sample,text=True,env=env,cwd=root,capture_output=True)
    print(mode,'compact bytes',len(text.encode()),r.returncode,r.stdout[-1200:],flush=True)
    r.check_returncode()
    found=re.fullmatch(r"'W386Ground\.p0' depends on axioms: \[([^\]]*)\]\s*",r.stdout)
    assert (found and set(found[1].split(', '))<={'propext','Classical.choice','Quot.sound'}) or r.stdout.strip()=="'W386Ground.p0' does not depend on any axioms"
    (root/'compact-proof.json').write_text(json.dumps(dict(mode=mode,bytes=len(text.encode()),sha256=sha256(text.encode()).hexdigest(),sample=decls[0],stdout=r.stdout),indent=2)+'\n')
