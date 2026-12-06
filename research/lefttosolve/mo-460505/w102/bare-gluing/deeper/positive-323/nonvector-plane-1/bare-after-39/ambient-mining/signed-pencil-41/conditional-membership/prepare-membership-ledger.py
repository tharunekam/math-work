"""Rebuild the two frozen bare incidence tables used by the specimen 323 conditional proofs."""
import argparse
import base64
import hashlib
import json
import subprocess
import sys
import zlib
from pathlib import Path

BASE=Path("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument("repo",type=Path);ap.add_argument("out",type=Path)
    a=ap.parse_args();work=a.out.resolve();work.mkdir(parents=True,exist_ok=True);s=a.repo.resolve()/BASE
    source=s/"short-domain/global-incidence.cpp";prep=s/"short-domain/prepare-global-incidence.py"
    assert sha(source)=="93bbdfd01c305cc34bd6b86c80918768166bd9412c31b1b6c433b494bf071e98"
    assert sha(prep)=="f60037bbffa7ca9761c97d29980a494d512b70c6c2dcee7f96923c92d31f5a2e"
    physical=bytearray()
    for start in [0,1150,2300,3450]:
        b=json.loads((s/f"short-domain/bare-physical-flags-{start}.json").read_text())
        d=zlib.decompress(base64.b64decode(b["flags_zlib_base64"],validate=True));assert b["plane_start"]==start and hashlib.sha256(d).hexdigest()==b["sha256"]
        physical.extend(d)
    overlay=json.loads((s/"nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json").read_text())
    assert hashlib.sha256(physical).hexdigest()==overlay["baseline_sha256"]
    for k in overlay["new_exterior_indices"]:assert not physical[k];physical[k]=2
    flags=work/"physical-6118.bin";flags.write_bytes(physical)
    assert sha(flags)=="6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea"
    inputs=work/"physical.txt";subprocess.run([sys.executable,str(prep),"--input",str(inputs)],check=True)
    line=list(map(int,inputs.read_text().splitlines()[1].split()));assert len(line)==436
    neg=lambda x:sum((2*(x//(3**i))%3)*3**i for i in range(7))
    chosen={}
    for k,v in zip(line[::2],line[1::2]):assert chosen.setdefault(min(k,neg(k)),v)==v
    assert len(chosen)==109
    (work/"native-initial.txt").write_text("".join(f"{k} {v}\n" for k,v in sorted(chosen.items())))
    body=source.read_text();marker=' ofstream output(string(argv[2])+".bin",ios::binary);';assert body.count(marker)==1
    output=""" vector<int> canon(total,total);
 for(int i=0;i<total;++i){int q=uf.root(i);canon[q]=min(canon[q],i);}
 ofstream keys(string(argv[2])+".groups",ios::binary);
 for(int i=0;i<total;++i){int q=canon[uf.root(i)];keys.write(reinterpret_cast<const char*>(&q),sizeof(q));}
 keys.close();
"""
    cpp=work/"incidence-classes.cpp";cpp.write_text(body.replace(marker,output+marker))
    exe=work/"incidence-classes";subprocess.run(["g++","-std=c++17","-O2","-o",str(exe),str(cpp)],check=True)
    subprocess.run([str(exe),str(inputs),str(work/"export")],check=True)
    assert sha(work/"export.groups")=="ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93"
if __name__=="__main__":main()
