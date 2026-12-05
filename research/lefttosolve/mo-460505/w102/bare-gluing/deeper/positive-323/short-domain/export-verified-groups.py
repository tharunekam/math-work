"""Obtain canonical group labels from the two independent incidence implementations and compare them byte for byte."""
import argparse
import hashlib
from pathlib import Path
import subprocess
H=Path(__file__).resolve().parent
def insert(source,marker,code):
    if source.count(marker)!=1:raise ValueError('unexpected pinned implementation')
    return source.replace(marker,code+marker)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--work',type=Path,required=True);p.add_argument('--bin-dir',type=Path,required=True);args=p.parse_args()
    w=args.work.resolve();b=args.bin_dir.resolve();b.mkdir(exist_ok=True,parents=True)
    initial=(H/'global-incidence.cpp').read_text()
    initial=insert(initial,' ofstream output(string(argv[2])+".bin"', '''
 vector<int> canon(total,total);
 for(int i=0;i<total;++i)canon[uf.root(i)]=min(canon[uf.root(i)],i);
 ofstream keys(string(argv[2])+".groups",ios::binary);
 for(int i=0;i<total;++i){int q=canon[uf.root(i)];keys.write(reinterpret_cast<const char*>(&q),sizeof(q));}
 keys.close();
''')
    independent=(H/'audit-global-incidence.cpp').read_text()
    independent=insert(independent,' ifstream expected(argv[2],ios::binary)', '''
 vector<int> canon(count,Fnum*V);
 for(int i=0;i<Fnum*V;++i)canon[vertex[i]]=min(canon[vertex[i]],i);
 ofstream keys(string(argv[2])+".checked-groups",ios::binary);
 for(int i=0;i<Fnum*V;++i){int q=canon[vertex[i]];keys.write(reinterpret_cast<const char*>(&q),sizeof(q));}
 keys.close();
''')
    for name,src,arguments in [('discover',initial,[w/'physical.txt',w/'export']),('audit',independent,[w/'independent.txt',w/'export.bin'])]:
        temp=w/(name+'.cpp');temp.write_text(src)
        subprocess.run(['g++','-O2','-std=c++17',str(temp),'-o',str(b/name)],check=True)
        subprocess.run([str(b/name),*map(str,arguments)],check=True)
    files=[w/'export.groups',w/'export.bin.checked-groups']
    hashes=[hashlib.sha256(f.read_bytes()).hexdigest() for f in files]
    if hashes[0]!=hashes[1]:raise ValueError('group memberships disagree')
    print('Verified group map SHA256',hashes[0])
if __name__=='__main__':main()
