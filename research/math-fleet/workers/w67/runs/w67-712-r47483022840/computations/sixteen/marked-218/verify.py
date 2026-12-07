"""Rebuild the ordinary marked ancestry and compare independent fourteen-point searches."""
import argparse
from hashlib import sha256
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

def binary_content(path):
    data=path.read_bytes()
    return gzip.decompress(data)if data.startswith(b'\x1f\x8b')else data

def stats(text):
    return {k:int(v)for k,v in re.findall(r'(\w+)=(\d+)',text)}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('small',type=Path)
    parser.add_argument('ordinary13',type=Path)
    parser.add_argument('--e133',type=Path,help='optional complete E133 roster with checked digest')
    parser.add_argument('--observed-binary',type=Path,help='optional complete independently generated binary E172 flag output; rerun terminal binary search on it')
    args=parser.parse_args()
    src=Path(__file__).resolve().parent
    small={}
    for n in (10,11,12):
        with gzip.open(args.small/f'zip{n}.json.gz','rt')as inp:small.update(json.load(inp))
    def given(n,es):
        return ''.join(w+'\n'for e in es for w in small[f's{n}e{e}']).encode()
    def run(*cmd,**kw):return subprocess.run([str(v)for v in cmd],check=True,**kw)
    def capture(*cmd,data=None):
        res=run(*cmd,input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        return res.stdout,res.stderr.decode()
    with tempfile.TemporaryDirectory()as tmp:
        d=Path(tmp);maxarg=str(2**64-1)
        for name,other in [('enumerate','emit'),('chain','emit_flags'),('old-centre','emit')]:
            run('gcc','-O3','-march=native',src/(name+'.c'),src/(other+'.c'),'-o',d/name)
        for name in ['unique','central','flags','binary','marked_limits']:
            run('g++','-O3','-std=c++20','-march=native',src/(name+'.cpp'),'-o',d/name)
        def layer(n,e,parents,total,count):
            inp=d/'input';inp.write_bytes(parents)
            left=subprocess.Popen([str(x)for x in [d/'enumerate',n,e,maxarg,inp,'-','-']],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            right=run(d/'unique',n+1,stdin=left.stdout,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            left.stdout.close();diagnostic=left.stderr.read().decode()
            assert left.wait()==0 and stats(diagnostic)['links']==total
            assert stats(right.stderr.decode())['types']==count and right.stdout.count(b'\n')==count
            return right.stdout
        if args.e133:
            e133=binary_content(args.e133)
        else:
            e73=layer(9,73,given(9,[52,53,54]),394666,71486)
            e100=layer(10,100,e73+given(10,[74,75]),767921,161567)
            e133=layer(11,133,given(11,[101,102])+e100,1254553,258105)
        assert e133.count(b'\n')==258105
        assert sha256(e133).hexdigest()=='3090ea3683233b7713b5652300ab4f00b22bce792dc8e275df1682b082760f6e'
        high=binary_content(args.ordinary13)
        assert sha256(high).hexdigest()=='0867b7dc1d787861eb1c0d25a83e7e1add481a574d0d1c64d8b8bf95664760c8'
        rows,diagnostic=capture(d/'central',218,data=high)
        central=stats(diagnostic)
        assert not rows and central['parents']==13715 and central['flags']==23534940 and central['candidate_flags']==0
        highmarks,diag=capture(d/'marked_limits',13,6,'/dev/stdin',data=high)
        old,diag=capture(d/'old-centre',13,218,maxarg,'/dev/stdin','-','-',data=highmarks)
        marked=stats(diag);assert not old and marked['parents']==353 and marked['links']==0 and marked['complete']==1
        starts,diag=capture(d/'flags',data=e133+given(12,[134,135,136]))
        lowtypes=stats(diag)
        assert lowtypes=={'parents':263075,'five_inside':45780,'six_outside':320}
        row13,diag=capture(d/'chain',12,172,maxarg,'/dev/stdin','-','-',data=starts)
        n13=stats(diag)
        row14,diag=capture(d/'chain',13,218,maxarg,'/dev/stdin','-','-',data=row13)
        n14=stats(diag)
        assert n13['parents']==46100 and n13['links']==1186 and n14['parents']==1186 and n14['links']==0 and not row14
        if args.observed_binary:
            alt13=binary_content(args.observed_binary)
        else:alt13,_=capture(d/'binary',12,172,data=starts)
        assert sorted(alt13.splitlines())==sorted(row13.splitlines())
        alt14,diag=capture(d/'binary',13,218,data=alt13)
        second=stats(diag)
        assert not alt14 and second['flags']==1186 and second['extensions']==0
        result={'unconditional_E133_classes':258105,'E133_sha256':sha256(e133).hexdigest(),
                'high13_ordinary_sha256':sha256(high).hexdigest(),'high13_new_centre':central,
                'high13_old_centre':marked,'low12_flags':lowtypes,'low13_whole_rows':n13,'low14_whole_rows':n14,
                'low13_sorted_sha256':sha256(b'\n'.join(sorted(row13.splitlines()))+b'\n').hexdigest(),
                'low13_equal_binary_roster':len(alt13.splitlines()),'low14_binary':second,
                'unconditional_order14_maximum_link_independence_at_218_edges':6}
        print(json.dumps(result,indent=2))
if __name__=='__main__':main()
