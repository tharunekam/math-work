"""Generate and kernel-check the literal W247 direction tables using stock Lean 4.33.1."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, tempfile

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('design',nargs='+',choices=['AlternatingFour','KleinFour'])
parser.add_argument('--lean',default='lean',help='stock Lean 4.33.1 executable')
parser.add_argument('--build',type=Path,help='new or empty directory for reproducible inputs and outputs')
parser.add_argument('--generate-only',action='store_true',help='emit sources without running the compiler')
args=parser.parse_args()
build=args.build or Path(tempfile.mkdtemp(prefix='w247-direction-kernel-'))
build=build.resolve()
build.mkdir(parents=True,exist_ok=True)
if any(build.iterdir()): raise SystemExit('Choose an empty build directory.')
src=build/'source'; obj=build/'objects'
src.mkdir(); obj.mkdir()
limit=['set_option maxRecDepth 100000','set_option maxHeartbeats 20000000']
log=[]
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def check(mod):
    if args.generate_only: return
    f=src/(mod+'.lean'); out=obj/(mod+'.olean')
    p=subprocess.run([args.lean,'-j1','-M650','-R',str(src),'-o',str(out),str(f)],
                     env=dict(os.environ,LEAN_PATH=str(obj)),capture_output=True,text=True)
    output=p.stdout+p.stderr
    row=dict(module=mod,source_sha256=digest(f),exit=p.returncode,output=output,
             object_sha256=digest(out) if p.returncode==0 and out.exists() else None)
    log.append(row)
    (build/'compiler.json').write_text(json.dumps(log,indent=2)+'\n')
    print(mod,p.returncode,output.strip(),flush=True)
    if p.returncode or not row['object_sha256'] or 'sorryAx' in output:raise RuntimeError(mod)

def module(name, imports, ns, body):
    s='\n'.join(['import '+x for x in imports]+['']+limit+['','namespace '+ns,'']+body+['','end '+ns,''])
    (src/(name+'.lean')).write_text(s)

for name in ['DirectionCertificate','SingleBitCertificate','BooleanCertificate','BlockCertificate']:
    origin = (here.parent/'kernel' if name=='DirectionCertificate' else here) / (name+'.lean')
    shutil.copyfile(origin,src/(name+'.lean'))
    check(name)

for n,table_file in [('AlternatingFour','direction-design-1.json'),('KleinFour','klein-four-design.json')]:
    if n not in args.design: continue
    native=(here.parent/'kernel'/(n+'.lean')).read_text()
    ns='W247.DirectionDesign.'+n
    prefix=native.split('theorem block_sizes',1)[0]
    assert 'def design : Table where' in prefix and '  owners := #' in prefix
    (src/(n+'Data.lean')).write_text(prefix+'\nend '+ns+'\n')
    blocks=prefix.split('  blocks := ',1)[1].split('\n  masks := ',1)[0]
    masks=prefix.split('  masks := ',1)[1].split('\n  owners := ',1)[0]
    compact=('import DirectionCertificate\nnamespace '+ns+'.Compact\nset_option maxRecDepth 100000\n'
      +'def blocks : Array (Array (Fin 66)) := '+blocks+'\n\ndef masks : Array Nat := '+masks
      +'\n\ndef compact : Table := ⟨blocks,masks,#[]⟩\nend '+ns+'.Compact\n')
    (src/(n+'Compact.lean')).write_text(compact)

    B=json.loads((here.parent/table_file).read_text())['blocks']
    ns='W247.DirectionDesign.'+n
    check(n+'Data')
    check(n+'Compact')
    chunks=[]
    def span(name,blockids,powerids):
        body=[]
        for i in blockids:
            vals=','.join(map(str,B[i]))
            body.extend([f'theorem block{i} : BlockFacts compact {i} := by',
              f'  have hr : row compact {i} = #[{vals}] := rfl',
              '  unfold BlockFacts','  rw [hr]',
              '  exact ⟨rfl, by decide +kernel, by decide +kernel⟩',''])
        for i in powerids:
            body.extend([f'theorem power{i} : checks (singleB compact {i}) = true := by rfl',''])
        module(name,[n+'Compact','BlockCertificate'],ns+'.Compact',body)
        try:
            check(name)
            chunks.append(name)
        except RuntimeError:
            if max(len(blockids),len(powerids))<=1:raise
            a=(len(blockids)+1)//2
            b=(len(powerids)+1)//2
            span(name+'L',blockids[:a],powerids[:b])
            span(name+'R',blockids[a:],powerids[b:])
    for g in range(36):
        span(n+'Small'+str(g).zfill(2),list(range(4*g,min(143,4*g+4))),list(range(2*g,min(66,2*g+2))))
    body=[]
    for prop,delta,prefix,count in [('allBlocks','BlockFacts compact','block',143),('allPowers','fun i => checks (singleB compact i) = true','power',66)]:
        target='BlockFacts compact i' if prop=='allBlocks' else 'checks (singleB compact i) = true'
        body.append(f'theorem {prop} : ∀ i : Fin {count}, {target}')
        for i in range(count):
            body.append(f'  | ⟨{i}, _⟩ => {prefix}{i}')
        body.append(f'  | ⟨n+{count}, h⟩ => by omega')
        body.append('')
    body.extend(['theorem compact_verified : Steiner compact :=',
                 '  steiner_of_block_facts compact (by rfl) allBlocks allPowers',''])
    module(n+'Complete',chunks,ns+'.Compact',body)
    check(n+'Complete')
    body=['theorem verified : Steiner design :=','  (steiner_congr_blocks (D := Compact.compact) (E := design) (by rfl)).mp Compact.compact_verified',
          '#print axioms verified']
    module(n+'Physical',[n+'Data',n+'Complete'],ns,body)
    check(n+'Physical')
