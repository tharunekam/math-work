"""Reconstruct the unconditioned marked-link exclusions at 12, 13 and 14 points."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('small',type=Path,help='directory with the zip10, zip11 and zip12 JSON gzip sources')
    ap.add_argument('ordinary13',type=Path,help='all 173 and 174 edge ordinary representatives, plain or gzip')
    args=ap.parse_args()
    src=Path(__file__).resolve().parent
    small={}
    for n in (10,11,12):
        with gzip.open(args.small/f'zip{n}.json.gz','rt')as f:small.update(json.load(f))
    encode=lambda words: ''.join(w+'\n'for w in words).encode()
    sha=lambda b:hashlib.sha256(b).hexdigest()
    def run(*cmd,**kw):return subprocess.run([str(a)for a in cmd],check=True,**kw)
    def cover(diag):
        high={int(k):int(v)for k,v in re.findall(r'(\d+):(\d+)',diag.split(';')[1])}
        return {str(k):high[k]for k in sorted(high)}
    def stages(producer,consumer):
        with tempfile.TemporaryFile()as log:
            left=subprocess.Popen([str(a)for a in producer],stdout=subprocess.PIPE,stderr=log)
            right=run(*consumer,stdin=left.stdout,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            left.stdout.close()
            if left.wait()!=0:raise RuntimeError('producer failed')
            log.seek(0);return right.stdout,log.read().decode(),right.stderr.decode()
    with tempfile.TemporaryDirectory()as tmp:
        d=Path(tmp)
        for name in ['enumerate','marked133','marked_lift']:
            run('gcc','-O3','-march=native',src/(name+'.c'),src/'emit.c','-o',d/name)
        for name in ['unique','marked_limits','independent']:
            run('g++','-O3','-std=c++20','-march=native',src/(name+'.cpp'),'-o',d/name)
        ordinary=[]
        def inputs(n,E):
            return encode(small[f's{n}e{E}'])
        def scan(n,threshold,name,data):
            path=d/name;path.write_bytes(data)
            z=run(d/'marked_limits',n,threshold,path,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            return z.stdout,cover(z.stderr.decode())
        def grow(binary,n,e,wordfile):
            return [d/binary,n,e,2**64-1,wordfile,'-','-']
        nine=d/'nine';nine.write_bytes(b''.join(inputs(9,e)for e in (52,53,54)))
        e73,log,_=stages(grow('enumerate',9,73,nine),[d/'unique',10])
        assert e73.count(b'\n')==71486 and 'links=394666 complete=1' in log
        ten=d/'ten';ten.write_bytes(e73+inputs(10,74)+inputs(10,75))
        assert ten.read_bytes().count(b'\n')==72660
        fail,log,m100=stages(grow('enumerate',10,100,ten),[d/'marked_limits',11,6,'/dev/stdin'])
        assert not fail and 'links=767921 complete=1' in log
        hi11=d/'high11';hi11.write_bytes(inputs(11,101)+inputs(11,102))
        m11={}
        for e in (101,102):
            fail,m11[str(e)]=scan(11,6,f'e{e}',inputs(11,e))
            assert not fail
        assert m11['102']=={'4':40}
        raw133,log133,cl133=stages(grow('marked133',11,133,hi11),[d/'unique',12])
        assert 'parents=1281338' in log133 and 'links=1861 complete=1' in log133
        assert 'words=1861 types=320' in cl133
        upper12={}
        for e in (134,135,136):
            fail,upper12[str(e)]=scan(12,6,f'e{e}',inputs(12,e));assert not fail
        four=inputs(12,136);assert four.count(b'\n')==4
        source=d/'seeds';source.write_bytes(raw133+four)
        result=run(*grow('marked_lift',12,172,source),stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        log172=result.stderr.decode()
        assert not result.stdout and 'parents=3488' in log172 and 'links=0 complete=1' in log172
        binary=run(d/'independent',source,stdout=subprocess.PIPE).stdout.decode().strip()
        assert 'parents=324 flags=3488 ' in binary and binary.endswith(' solutions=0')
        bitrows=args.ordinary13.read_bytes()
        if bitrows.startswith(b'\x1f\x8b'):bitrows=gzip.decompress(bitrows)
        assert bitrows.count(b'\n')==13715
        fail,h13=scan(13,7,'ordinary13',bitrows);assert not fail
        output={'order9_to10_labelled':394666,'order10_source_count':72660,'E100_labelled':767921,
                'E100_peak_on_labelled':cover(m100),'higher_11':m11,
                'E133_marked_log':log133.strip().splitlines(),'E133_marked_normalization':cl133.strip(),
                'E133_marked_roster_sha256':sha(raw133),'higher_12':upper12,
                'E172_marked_log':log172.strip().splitlines(),'E172_binary':binary,
                'higher_13_roster_sha256':sha(bitrows),'higher_13':h13,
                'unconditional_max_link_independence':{'E172_order13':6,'E218_order14':7}}
        print(json.dumps(output,indent=2))
if __name__=='__main__':main()
