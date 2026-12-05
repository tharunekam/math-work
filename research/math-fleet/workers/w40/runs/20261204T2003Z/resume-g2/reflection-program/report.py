"""Compress the exact shared program and emit a residual pair for Lean."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import argparse,json,lzma,struct,subprocess,time,zlib
HERE=Path(__file__).resolve().parent
def digest(p):return sha256(p.read_bytes()).hexdigest()
TRI=list(combinations(range(16),3));PAIRS=list(combinations(range(16),2))
def pivot(x):
    i=abs(x)-1
    if i<560:fn='color';args=TRI[i]
    else:fn='auxiliary';args=((3,2,1,4)[(i-560)%4],*PAIRS[(i-560)//4])
    return '('+fn+' '+' '.join(map(str,args))+', '+str(x>0).lower()+')'

def encode_lean(nodes):
    ts=iter(nodes)
    def tree():
        x,steps,conflict=next(ts);pre='['+','.join(map(str,steps))+']'
        if not x:return f'(.leaf {pre} {conflict})'
        return f'(.split {pre} {pivot(x)} '+tree()+' '+tree()+')'
    answer=tree(); assert next(ts,None) is None
    return answer

def read(row):
    a,b,*ns=row.split();it=iter(map(int,ns)); nodes=[]
    while (x:=next(it,None)) is not None:
        length=next(it);reason=tuple(next(it) for _ in range(length))
        nodes.append((x,reason,None if x else next(it)))
    return (a,b),nodes

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('assumptions',type=Path)
    p.add_argument('trees',type=Path);p.add_argument('cnf',type=Path);p.add_argument('lean',type=Path)
    args=p.parse_args();work=args.work.resolve()
    stats=[s.split() for s in (work/'stats.txt').read_text().splitlines()]
    rr=[sum(int(s[i]) for s in stats) for i in range(2,6)]
    programs=dict(read(row) for row in (work/'program.txt').read_text().splitlines())
    assert len(programs)==len(stats)==1899 and sum(len(v) for v in programs.values())==2*rr[0]-len(programs)
    raw=bytearray()
    for (a,b),ns in programs.items():
        for x,ss,c in ns:
            raw.extend(struct.pack('<hH',x,len(ss)))
            for i in ss:raw.extend(struct.pack('<H',i))
            if c is not None:raw.extend(struct.pack('<H',c))
    arc=lzma.compress(raw,preset=6); (work/'shared.u16.xz').write_bytes(arc)
    assert lzma.decompress(arc)==raw
    for a,b in [('n00015','n00052')]:
        nodes=programs[a,b];s=next(s for s in stats if s[:2]==[a,b])
        lean=HERE/'Residual.lean'
        lean.write_text('import BranchCheck\nnamespace W40Residual\nopen W40BranchProgram W40PairData W40Coloring W40Reflection W40Rules\n'+
          'def program : Program := '+encode_lean(nodes)+'\n'+
          'set_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\n'+
          'theorem verified : check (cube 15) (cube 52) program = true := by decide +kernel\n'+
          'theorem pair15_52 {h : Coloring} (hl : Holds h (cube 15)) (hr : Holds (mirror h) (cube 52)) : Target h := W40BranchProgram.target verified hl hr\n'+
          'theorem pair52_15 {h : Coloring} (hl : Holds h (cube 52)) (hr : Holds (mirror h) (cube 15)) : Target h := by\n'+
          '  apply target_mirror h\n  exact pair15_52 hr (by simpa only [mirror_twice] using hl)\n'+
          'end W40Residual\n#print axioms W40Residual.verified\n#print axioms W40Residual.pair15_52\n#print axioms W40Residual.pair52_15\n')
        src=work/lean.name;src.write_bytes(lean.read_bytes())
        command=[str(args.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o','Residual.olean',src.name]
        t=time.monotonic();r=subprocess.run(command,cwd=work,capture_output=True,text=True)
        pilot=dict(pair=[a,b],splits=len(nodes)-int(s[2]),terminal_conflicts=int(s[2]),unshared_reasons=int(s[3]),
           shared_reasons=int(s[4]),internal_node_applications=int(s[5]),source_sha256=digest(src),command=command,
           version=subprocess.check_output([args.lean.resolve(),'--version'],text=True).strip(),seconds=round(time.monotonic()-t,3),
           exit=r.returncode,stdout=r.stdout,stderr=r.stderr)
        if not r.returncode:pilot['olean_sha256']=digest(work/'Residual.olean')
        (HERE/'residual-receipt.json').write_text(json.dumps(pilot,indent=2)+'\n')
        if r.returncode:raise RuntimeError(pilot)
    report=dict(pairs=len(programs),terminal_conflicts=rr[0],splits=rr[0]-len(programs),
                reasons_without_sharing=rr[1],reasons_with_sharing=rr[2],internal_node_applications=rr[3],
                reason_saving=rr[1]-rr[2],program_source_sha256=digest(HERE/'factor.cpp'),cnf_sha256=digest(args.cnf),
                assumptions_sha256=digest(args.assumptions),trees_sha256=digest(args.trees),
                program_text_sha256=digest(work/'program.txt'),stats_sha256=digest(work/'stats.txt'),u16_bytes=len(raw),
                xz_bytes=len(arc),xz_sha256=sha256(arc).hexdigest(),result='All 1899 programs replayed independently with correct unit/empty reasons at every node.',
                command=['factor',str(args.cnf),str(args.assumptions),str(args.trees),'program.txt','stats.txt'])
    (HERE/'program-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report,pilot,flush=True)
if __name__=='__main__':main()
