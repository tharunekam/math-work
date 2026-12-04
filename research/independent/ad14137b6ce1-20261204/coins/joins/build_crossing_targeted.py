"""Further prune the wide exact crossing recurrence by necessary endpoint envelopes."""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess
from build_crossing_wide import build
HERE=Path(__file__).resolve().parent
def targeted(dest,limbs):
    plain=dest.with_name(dest.name+'_base');build(plain,limbs)
    src=plain.with_suffix('.cpp').read_text()
    anchor='int main(int argc,char**argv) {'
    src=src.replace(anchor,(HERE/'crossing_target_filter.hpp').read_text()+'\n'+anchor)
    old='if(ext[w1][0]<d*ml) return 0;'
    src=src.replace(old,old+'\n    TerminalTargets targets(nodes,w1,a,d,ml,mh);\n'
                    '    if(!verify&&!targets.hit(0,0,0,ext[w1][0],w1,0))return 0;')
    old='if(!verify && (v>d*mh || v+ext[w1-w][child]<d*ml))continue;'
    new='if(!verify&&!targets.hit(pp,nn,v,ext[w1-w][child],w1-w,child))continue;'
    assert src.count(old)==1
    src=src.replace(old,new)
    path=dest.with_suffix('.cpp');path.write_text(src)
    subprocess.run(['g++','-std=c++17','-O3',path,'-o',dest],check=True)
    print(sha256(src.encode()).hexdigest())
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('dest',type=Path);p.add_argument('limbs',type=int)
    args=p.parse_args();targeted(args.dest,args.limbs)
