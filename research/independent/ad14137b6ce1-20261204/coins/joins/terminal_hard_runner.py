"""Build the stronger fixed-width terminal checker without changing its frozen baseline."""

from array import array
from hashlib import sha256
from pathlib import Path
import argparse
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TYPES = '#include <algorithm>'
DECL = 'Layer now(cap),next(cap);'
TEST = 'if(fits(a,m-radius[t])||fits(b,m-std::max(1,radius[t]))){'

def build(executable):
    baseline = (HERE/'terminal_bad_words.cpp').read_text()
    header = (HERE/'terminal_hard_suffix.hpp').read_text()
    for needle in (TYPES,DECL,TEST):
        assert baseline.count(needle)==1
    program = baseline.replace(TYPES,header+'\n'+TYPES)
    program = program.replace(DECL,'HardSuffixTable hard(m,width);\n    '+DECL)
    program = program.replace(TEST, 'if(fits(a,m-radius[t])||fits(b,m-std::max(1,radius[t])) || hard.covers(a,b,t)){')
    source = executable.with_suffix('.cpp')
    source.write_text(program)
    subprocess.run(['g++','-O3','-std=c++17','-mpopcnt',source,'-o',executable],check=True)
    print(sha256(program.encode()).hexdigest())

def pack(source,dest):
    assert sys.byteorder=='little'
    with source.open() as fp,dest.open('wb') as out:
        m,width,joint=map(int,next(fp).split())
        out.write(struct.pack('<III',m,width,joint))
        for t in range(width+1):
            tt,_,n=map(int,next(fp).split());assert tt==t and n<=512
            pairs=[tuple(int(i,16) for i in next(fp).split()) for _ in range(n)]
            out.write(struct.pack('<I',n))
            words=(n+63)//64
            for flip in [False, True]:
                lookup=array('Q')
                for p in range(m+1):
                    for q in range(m+1):
                        v=0
                        for i,(a,d) in enumerate(pairs):
                            test=(d if joint else a) if flip else a
                            pos=(q*(m+2)+p) if flip else (p*(m+2)+q)
                            v|=((test>>pos)&1)<<i
                        lookup.extend((v>>(64*j))&((1<<64)-1) for j in range(words))
                lookup.tofile(out)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--build',type=Path)
    ap.add_argument('--pack',type=Path,nargs=2)
    a=ap.parse_args()
    if a.build:build(a.build)
    if a.pack:pack(*a.pack)
