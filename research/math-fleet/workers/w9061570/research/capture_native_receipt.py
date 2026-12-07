"""Reproduce a pinned native module check and explicit source-level axiom audit."""
import argparse,hashlib,json,subprocess as sp
from pathlib import Path

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('module')
    ap.add_argument('base')
    ap.add_argument('declarations',nargs='+')
    ap.add_argument('--lean',default='../../w9061560/native-lean/runtime/bin/lean')
    args=ap.parse_args()
    assert args.module.isidentifier() and all(x.isidentifier() for x in args.declarations)
    module=args.module;f=Path(module+'.lean');olean=Path(module+'.olean')
    cmd=[args.lean,'-j','1','-DautoImplicit=false','-o',str(olean),str(f)]
    check=sp.run(cmd,capture_output=True)
    stdout=(check.stdout+check.stderr).decode();assert check.returncode==0 and stdout=='',stdout
    names=['OeisA67599Research.'+d for d in args.declarations]
    guard=''.join('#print axioms '+n+'\n'for n in names)
    audit=Path(module+'Audit.lean');audit.write_text(f.read_text()+'\n'+guard)
    gc=[args.lean,'-j','1','-DautoImplicit=false',str(audit)];z=sp.run(gc,capture_output=True)
    txt=z.stdout.decode();assert not z.returncode and not z.stderr and not any(x in txt for x in ['warning:','error:','sorryAx'])
    for n in names:
        ln=next(x for x in txt.splitlines()if ("'"+n+"'") in x)
        if 'does not depend on any axioms' not in ln:
            ax=ln.split('depends on axioms: [',1)[1].rstrip(']').split(', ')
            assert set(ax)<={'propext','Quot.sound','Classical.choice'},ax
    r=dict(source=f.name,source_git=sp.check_output(['git','hash-object',str(f)],text=True).strip(),source_base=args.base,lean_version=sp.check_output([args.lean,'--version'],text=True).strip(),command=cmd,status=check.returncode,stdout_stderr=stdout,olean_sha256=hashlib.sha256(olean.read_bytes()).hexdigest(),guard=guard,guard_command=gc,guard_exit=z.returncode,guard_stdout=txt,guard_stderr='')
    Path(module+'-receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(r['source_git'],txt)
if __name__=='__main__':main()
