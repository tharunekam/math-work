"""Assemble the exact accepted final theorem and its complete import closure into the registered proof path."""
from pathlib import Path
import argparse,hashlib,json,re,zipfile

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('archive',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    raw=args.archive.read_bytes()
    if hashlib.sha256(raw).hexdigest()!='9172fa2c09c92d10b114b8e04af5a2dbb212f36024be41b0a91ef9109b152bf4':
        raise ValueError('final accepted archive changed')
    with zipfile.ZipFile(args.archive) as z:
        if z.testzip() is not None:raise ValueError('invalid ZIP')
        modules={Path(n).stem:z.read(n).decode('utf-8') for n in z.namelist() if n.endswith('.lean')}
    names=[];done=set();external=set()
    def visit(name):
        if name in done:return
        done.add(name)
        for dep in re.findall(r'^import (\S+)\s*$',modules[name],re.M):
            if dep in modules:visit(dep)
            elif dep=='Init':continue
            elif dep.startswith('Mathlib'):external.add(dep)
            else:raise ValueError('unavailable import: '+dep)
        names.append(name)
    visit('W402Final')
    public='Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1'
    parent='OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1'
    canonical='OMAReductions.'+parent.split('.')[1]
    chunks=['import '+canonical+'\n']+['import '+lib+'\n' for lib in sorted(external)]
    chunks.append('\n/-! The two-defect case for graphs on three through twenty-one vertices. -/\n')
    checks={}
    for name in names:
        src=modules[name]
        sums=hashlib.sha256(src.encode()).hexdigest()
        if name=='W402Final' and sums!='d288e8e66b051d1a74f2212ab06d1f606aabcbfe9048ceab2c6ed40f8648d92c':raise ValueError('final theorem changed')
        body='\n'.join(l for l in src.splitlines() if not l.startswith(('import ','#print axioms '))).strip()
        chunks.append('\n'+body+'\n')
        checks[name]={'bytes':len(src.encode()),'sha256':sums}
    chunks.append('\ntheorem OMA.solution : '+parent+'.H1 := W402.Final.bounded_two_defects\n')
    out=args.output/'proofs'/(public+'.lean');out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(''.join(chunks))
    result={'source':public,'decl':parent+'.H1','archive':hashlib.sha256(raw).hexdigest(),'modules':len(names),
            'source_bytes':out.stat().st_size,'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'inputs':checks}
    (args.output/'closure.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='inputs'}))
if __name__=='__main__':main()
