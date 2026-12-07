"""Compare a signed interpolation census to an independently selected systematic parity check.

Reads the immutable three-host source SHA below. Builds an alternative binary that chooses
the last 27 nodes as an information set, verifies each additional node by direct interpolation,
and checks signed-period violations with only those 27 determining nodes. Comparison fails
if even one aggregate or individual input's violation count differs. Use paths to the three
decodable TSVs, followed by inclusive modulus bounds; a matching native census must already
be recorded in the reference file.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess
import tempfile
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path);ap.add_argument('reference',type=Path)
    ap.add_argument('tsvs',nargs=3,type=Path);ap.add_argument('lo',type=int);ap.add_argument('hi',type=int)
    args=ap.parse_args()
    src=args.source.read_text()
    if sha256(src.encode()).hexdigest()!='53581f2011c90e7647203cb455698bc5f2ad80aec5a584121bb41f386f6b0d45':raise ValueError("wrong source")
    first=src.index('            for(int i=0;i<n;++i){\n                int den=1;')
    end=src.index('            std::array<std::vector<Placed>,3> candidates;',first)
    alt=src[:first]+'''            // Interpolate on nodes n-27 through n-1. For each other node h,
            // compare its actual value to the Lagrange interpolation on this common basis.
            for(int i=ns;i<n;++i){
                int den=1;
                for(int j=ns;j<n;++j)if(i!=j)den=f.mult(den,f.sub(z[i],z[j]));
                w[i]=f.div(1,den);
            }
            for(int h=0;h<ns;++h){
                int value=1;
                for(int j=ns;j<n;++j)value=f.mult(value,f.sub(z[h],z[j]));
                for(int j=ns;j<n;++j)factors[j][h]=f.div(f.mult(value,w[j]),f.sub(z[h],z[j]));
                factors[h][h]=f.minus[1];
            }
'''+src[end:]
    needle='for(int j=0;j<n;++j){\n                        int delta=f.sub(f.square[x],z[j]);'
    assert alt.count(needle)==1
    alt=alt.replace(needle,needle.replace('j=0','j=ns'))
    with tempfile.TemporaryDirectory() as work:
        wd=Path(work);cpp=wd/'check.cpp';exe=wd/'check'
        cpp.write_text(alt)
        subprocess.run(['c++','-Wno-return-type','-std=c++17','-O3','-I',str(args.source.resolve().parent),str(cpp),'-o',str(exe)],check=True)
        run=subprocess.run([str(exe),*map(str,args.tsvs),str(args.lo),str(args.hi)],check=True,stdout=subprocess.PIPE,text=True)
    expected=[s for s in args.reference.read_text().splitlines() if args.lo<=int(s.split()[0])<=args.hi]
    got=run.stdout.splitlines()
    if not expected or got!=expected:raise ValueError(f"different field profiles: {len(expected)} vs {len(got)}")
    print(run.stdout,end='')
    print('validated',len(got),'field profiles',sha256(run.stdout.encode()).hexdigest())
if __name__=='__main__':main()
