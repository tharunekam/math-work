"""Regenerate every positive-window certificate from its exact ordered seed and verify the complete tree."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory',type=Path,default=Path(__file__).resolve().parent)
    parser.add_argument('--fork',type=Path,help='Local checkout or bare mirror of tharunekam/open-math-agents at the recorded immutable head')
    parser.add_argument('--profile',type=int,action='append',choices=range(15))
    args=parser.parse_args()
    root=args.directory
    records=json.loads((root/'all-four-window-obstructions.json').read_bytes())
    cases={r['profile']:r for role in records['source_files'].values()for r in role['cases']}
    selection=[*range(15)] if args.profile is None else args.profile
    if args.fork:
        for role in records['source_files'].values():
            path=records['clean_fork_commit']+':'+role['upstream_path']
            data=subprocess.check_output(['git','-C',str(args.fork),'show',path])
            assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==role['git_blob']
            for i,case in enumerate(role['cases']):
                k=case['profile']
                units=[list(map(int,l.split())) for l in (root/'units'/f'profile{k}.units').read_text().splitlines()]
                for field,sign in [('red',1),('blue',-1)]:
                    found=re.findall(rb'^def '+field.encode()+str(i).encode()+rb' : Nat := (0x[0-9a-fA-F]+)\s*$',data,re.M)
                    assert len(found)==1 and int(found[0],16)==sum(1<<x for x,v in units if v==sign)
    with tempfile.TemporaryDirectory()as temporary:
        work=Path(temporary)
        compile_cmd=['c++','-Wall','-Wextra','-pedantic','-O3','-std=c++20']
        for name in ['positive_window','verify_profile']:
            subprocess.run(compile_cmd+[root/(name+'.cpp'),'-o',work/name],check=True)
        for k in selection:
            expected=cases[k]
            units=root/'units'/f'profile{k}.units'
            assert expected['unit_sha256']==hashlib.sha256(units.read_bytes()).hexdigest()
            cert=work/'trace.bin'
            subprocess.run([work/'positive_window',units,cert,str(expected['nodes']),'probe'],check=True)
            with cert.open('rb')as f:
                assert hashlib.file_digest(f,'sha256').hexdigest()==expected['trace_sha256']
                f.seek(0)
                result=subprocess.check_output([work/'verify_profile',units],stdin=f,text=True)
            observed=list(map(int,result.split()))
            assert observed==[expected[key]for key in ['nodes','terminal_progressions','max_red_depth']]
            print(k,*observed,expected['trace_sha256'],flush=True)
if __name__=='__main__':
    main()
