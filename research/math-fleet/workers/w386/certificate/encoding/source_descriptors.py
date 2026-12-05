"""Pack rule coordinates by family and check their exact ground clause interpretation in pinned Lean."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
import gzip,json,subprocess,sys,time,tempfile,os
HERE=Path(__file__).resolve().parent
CERT=HERE.parent
if not (HERE/'render.py').exists():
    sys.path.insert(0,str(CERT/'native'))
from render import table
from central_search import formula,SPLIT

TAGS=('packet','noTrue5','noFalse6','joined44','joined35','end3True','end4True','end4False','end5False','unit')
SCHEMES=[
    ('abcde',['-abc','-bcd','-cde']),('abcdef',['+abc','+bcd','+cde','+def']),
    ('ab',['-3ab','-2ab']),('ab',['-1ab','-4ab']),('axb',['-axb','+1ab']),
    ('axyb',['-axy','-xyb','+3ab']),('axyb',['+axy','+xyb','+2ab']),
    ('axyzb',['+axy','+xyz','+yzb','+4ab'])]
PREFIX='''import Init
namespace W386Source
def choose2 (n : Nat) := n*(n-1)/2
def choose3 (n : Nat) := n*(n-1)*(n-2)/6
def color (a b c : Nat) : Nat :=
  (560 - choose3 (16-a)) + (choose2 (15-a) - choose2 (16-b)) + (c-b-1)
def aux (t a b : Nat) : Nat :=
  560 + (t-1)*120 + (120 - choose2 (16-a)) + (b-a-1)
def pos (v : Nat) := 2*v+1
def neg (v : Nat) := 2*v
def sign (v b : Nat) := 2*v+b%2
def coord (v n : Nat) := (v >>> (4*n)) &&& 15
def sourceLiterals (j : Nat) : List Nat :=
  let tag := j >>> 24
  let code := j &&& 16777215
  match tag with
  | 0 =>
    let s := code &&& 1
    let slot := (code >>> 1) &&& 3
    let f := code >>> 3
    let a := coord f 3
    let b := coord f 2
    let c := coord f 1
    let d := coord f 0
    let x := color a b c
    let y := color a b d
    let z := color a c d
    let w := color b c d
    let t := 1-s
    match slot with
    | 0 => [sign x t, sign y s, sign z t]
    | 1 => [sign x t, sign y s, sign w t]
    | 2 => [sign x t, sign z s, sign w t]
    | _ => [sign y t, sign z s, sign w t]
'''


def decoder():
    text=PREFIX
    for tag,(args,lits) in enumerate(SCHEMES,1):
        text+=f'  | {tag} =>\n'
        for k,a in enumerate(args):
            text+=f'    let {a} := coord code {len(args)-k-1}\n'
        def entry(s):
            sg='pos' if s[0]=='+' else 'neg'
            words=' '.join(s[1:])
            return sg+' ('+('aux ' if s[1].isdigit() else 'color ')+words+')'
        text+='    ['+', '.join(map(entry,lits))+']\n'
    return text+'''  | _ =>
    let f := code >>> 1
    [sign (color (coord f 2) (coord f 1) (coord f 0)) (code &&& 1)]
'''


def encode(key):
    name,*xs=key
    if name=='packet':*xs,slot,sign=xs
    elif name=='unit':*xs,sign=xs
    val=0
    for p in xs:
        assert 0<=p<16
        val=16*val+p
    if name=='packet':val=8*val+2*slot+int(sign)
    elif name=='unit':val=2*val+int(sign)
    assert val<1<<24
    return (TAGS.index(name)<<24)|val


def directory(vals,group):
    out=[]
    for base in range(0,len(vals),group):
        xs=vals[base:base+group];low=min(xs)
        offsets=[x-low for x in xs];width=max(offsets).bit_length()
        full=low+(width<<28)+(sum(x<<(j*width) for j,x in enumerate(offsets))<<33)
        for j,x in enumerate(xs):
            assert (full%2**28)+((full>>(33+((full>>28)%32)*j))%2**((full>>28)%32))==x
        out.append(full)
    bits=group.bit_length()-1
    return table('sourceGroup',out)+f'''
def descriptor (i : Nat) : Nat :=
  let p := sourceGroupRead (i >>> {bits})
  let w := (p >>> 28) &&& 31
  (p &&& 268435455) + ((p >>> (33+w*(i &&& {group-1}))) % (1 <<< w))
'''


def main(mode,lean):
    q=next(z for z in (CERT/'opt-upstream',CERT.parent/'geometry') if (z/(mode+'-optimized.lrat.gz')).is_file())
    path=q/(mode+'-optimized.lrat.gz')
    case=int(mode[1]);_,v,rows,_=formula(SPLIT,case)
    with gzip.open(path,'rb') as f:
        ids=set()
        for ln in f:
            z=list(map(int,ln.split()));a=z.index(0,1)
            ids.update(j for j in z[a+1:-1] if j<=len(rows))
    encoded=sorted((encode(rows[i-1][0]),i) for i in ids)
    vals=[x for x,i in encoded];assert len(set(vals))==len(vals)
    tb={g:directory(vals,g) for g in (4,8,16,32,64)}
    sizes={g:len(s.encode()) for g,s in tb.items()};group=min(sizes,key=sizes.get)
    pre=decoder()+tb[group]
    gold=[[2*(abs(x)-1)+(x>0) for x in rows[i-1][1]] for _,i in encoded]
    def pack(c):
        w=1
        for x in reversed(c):w=(w<<12)+x
        return w
    body=pre+table('reference',[pack(c) for c in gold])+'''
def packLits (row : List Nat) : Nat := row.foldr (fun x w => (w <<< 12)+x) 1
def agrees (i : Nat) : Bool := packLits (sourceLiterals (descriptor i)) == referenceRead i
set_option maxHeartbeats 0
set_option maxRecDepth 100000
'''
    names=[];chunks=[]
    for i in range(0,len(vals),32):
        name=f'slice{i}';names.append(name)
        chunks.append(f'theorem {name} : ((List.range {min(32,len(vals)-i)}).all fun k => agrees ({i}+k)) = true := by decide +kernel\n')
    output=HERE/(mode+'-source-table.lean');output.write_text(pre+'end W386Source\n')
    start=time.monotonic();binary=str(Path(lean).resolve());stdout=[];full_hash=sha256()
    base=body+'end W386Source\n';full_hash.update(base.encode())
    def run(args,cwd,env,src=None):
        task=subprocess.run([binary,'-j1','-M','1300',*args],input=src,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=cwd,env=env)
        if task.returncode:raise RuntimeError((task.returncode,args,task.stdout[-1500:]))
        return task.stdout
    with tempfile.TemporaryDirectory(dir=HERE) as temp:
        folder=Path(temp)
        (folder/'DescriptorReference.lean').write_text(base)
        env=dict(os.environ,LEAN_PATH=str(folder))
        run(['-o','DescriptorReference.olean','DescriptorReference.lean'],folder,env)
        for a in range(0,len(chunks),4):
            block='import DescriptorReference\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace W386Source\n'+''.join(chunks[a:a+4])+'end W386Source\n'+''.join('#print axioms W386Source.'+z+'\n' for z in names[a:a+4])
            full_hash.update(block.encode())
            log=run(['--stdin'],folder,env,block)
            for name in names[a:a+4]:
                entries=[w for w in log.splitlines() if w.startswith("'W386Source."+name+"' ")]
                assert len(entries)==1 and entries[0].endswith(('does not depend on any axioms','depends on axioms: [propext]')),entries
            stdout.append(log)
            print(mode,'verified rows',min(32*(a+4),len(vals)),flush=True)
    record=dict(mode=mode,trace_sha256=sha256(path.read_bytes()).hexdigest(),geometric_rows=len(vals),
        rules=dict(Counter(rows[i-1][0][0] for _,i in encoded)),directory_options_bytes=sizes,
        selected_group=group,complete_source_bytes=output.stat().st_size,source_sha256=sha256(output.read_bytes()).hexdigest(),
        compilation_input_sha256=full_hash.hexdigest(),literal_checks=sum(map(len,gold)),
        slices=len(names),exit=0,compiler=subprocess.check_output([binary,'--version'],text=True).strip(),
        stdout_sha256=sha256(''.join(stdout).encode()).hexdigest(),seconds=round(time.monotonic()-start,2))
    (HERE/(mode+'-source-audit.json')).write_text(json.dumps(record,indent=2)+'\n')
    print(record,flush=True)
if __name__=='__main__':main(sys.argv[1],sys.argv[2])
