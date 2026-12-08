"""Compile a disjoint set of exact sparse observer relations with stock Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def integer_polynomial(v):
    if len(v)!=3 or any(type(x)!=int for x in v):
        raise ValueError('invalid field coefficient')
    return '⟨'+','.join(map(str,[*v,0]))+'⟩'

def record(r):
    shape,word,goal,d,weights=r
    w=','.join(f'({i},{integer_polynomial(c)})' for i,c in weights)
    return f'⟨.{shape},{word},{goal},{integer_polynomial(d)},[{w}]⟩'

def render(name,rows):
    return ('import CappedSparseRows\nnamespace Erdos132.CappedSparseRows.'+name+
            '\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n'+
            '\ndef certificates : Array Certificate := #[\n  '+',\n  '.join(map(record,rows))+
            '\n]\n\ntheorem checked : certificates.all verify = true := by decide +kernel\n'+
            'end Erdos132.CappedSparseRows.'+name+'\n#print axioms Erdos132.CappedSparseRows.'+
            name+'.checked\n')

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--four',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    parser.add_argument('--shards',type=int,default=1)
    parser.add_argument('--shard',type=int,default=0)
    parser.add_argument('--commit',required=True)
    args=parser.parse_args()
    if not 0<=args.shard<args.shards<=160:
        raise ValueError('invalid shard')
    here=Path(__file__).resolve().parent
    certs=here/'sparse-star-certificates.jsonl'
    if digest(certs)!='6ab13e522c8512e27d27aa0a5691ef1e400f3d5222d0f58c56f64dc673020459':
        raise ValueError('wrong certificate array')
    rows=[json.loads(l) for l in certs.read_text().splitlines()]
    arrays=re.findall(r'\| \.(hex|hept)=>#\[([\d,\s]+)\]',(here.parent/'CappedStarBank.lean').read_text())
    bank=[(kind,int(w)) for kind,nums in arrays for w in nums.split(',')]
    if [(r[0],r[1]) for r in rows]!=bank or len(bank)!=5092:
        raise ValueError('certificate words differ from the proved symmetry representatives')
    out=args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=str(out))
    version=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
    if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise ValueError('unexpected Lean toolchain: '+version)
    (out/'lean-version.txt').write_text(version+'\n')
    entries=[]
    def check(src,data,decl=None):
        dest=out/(src+'.lean')
        dest.write_text(data)
        cmd=['lean','-j1','-s','65536','-o',src+'.olean',src+'.lean']
        proc=subprocess.run(cmd,cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print('+',' '.join(cmd),'exit',proc.returncode,flush=True)
        print(proc.stdout,end='',flush=True)
        (out/(src+'.log')).write_text(proc.stdout)
        entries.append({'module':src,'command':cmd,'source_sha256':digest(dest),'exit_status':proc.returncode,
                        'stdout_sha256':digest(out/(src+'.log'))})
        (out/'modules.json').write_text(json.dumps(entries,indent=2)+'\n')
        proc.check_returncode()
        if re.search(r'\b(?:sorry|admit|sorryAx|native_decide|axiom)\b',data) or 'warning:' in proc.stdout or 'sorryAx' in proc.stdout:
            raise ValueError('proof or audit failure '+src)
        if decl and "'"+decl+"' depends on axioms: [propext]" not in proc.stdout:
            raise ValueError('unexpected axiom report for '+src)
        for ax in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',proc.stdout):
            if set(re.findall(r'[\w.]+',ax))-{'propext','Classical.choice','Quot.sound'}:
                raise ValueError('unapproved axiom in '+src)
    check('FourCoefficient',args.four.read_text())
    check('CappedSparseRows',(here/'CappedSparseRows.lean').read_text())
    for start in range(args.shard*32,len(rows),args.shards*32):
        name='CappedWitness%03d'%(start//32)
        check(name,render(name,rows[start:start+32]),'Erdos132.CappedSparseRows.'+name+'.checked')
    (out/'receipt.json').write_text(json.dumps({'commit':args.commit,'lean':version,'shard':args.shard,
        'shards':args.shards,'bank_size':len(rows),'certificates_sha256':digest(certs),'exit_status':0},indent=2)+'\n')
if __name__=='__main__':main()
