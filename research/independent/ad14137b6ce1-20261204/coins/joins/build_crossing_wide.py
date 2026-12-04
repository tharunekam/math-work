"""Reuse the frozen scalar crossing recurrence with paged counts beyond 127 bits."""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess

HERE=Path(__file__).resolve().parent
def build(dest,limbs):
    raw=(HERE/'exact_crossing.cpp').read_text()
    header=(HERE/'exact_crossing_wide.hpp').read_text()
    lo=raw.index('using Count = ');hi=raw.index('struct Node {')
    raw=raw[:lo]+f'#define CROSSING_LIMBS {limbs}\n'+header+'\nusing Pair=std::pair<int,int>;\n'+raw[hi:]
    lo=raw.index('struct Layer {');hi=raw.index('int main(')
    raw=raw[:lo]+'using Layer=WideLayer;\n'+raw[hi:]
    raw=raw.replace('w1>127',f'w1>{64*limbs-1}')
    raw=raw.replace('for(int key:current.active){',
                    'for(std::size_t cell=0;cell<current.active.size();++cell){\n            int key=current.active[cell];')
    raw=raw.replace('current.counts[key]','current.counts[cell]')
    source=dest.with_suffix('.cpp');source.write_text(raw)
    subprocess.run(['g++','-std=c++17','-O3',source,'-o',dest],check=True)
    print(sha256(raw.encode()).hexdigest())
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('dest',type=Path);p.add_argument('limbs',type=int,choices=[3,4,5,8])
    a=p.parse_args();build(a.dest,a.limbs)
