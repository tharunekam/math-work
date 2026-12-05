"""Record additions and modifications in the two Lean directories, grouped by immutable tree."""
import argparse
from collections import defaultdict
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('input',type=Path)
parser.add_argument('out',type=Path)
parser.add_argument('first',type=int,nargs='?',default=0)
parser.add_argument('step',type=int,nargs='?',default=1)
parser.add_argument('--family')
args=parser.parse_args()
data=json.loads(args.input.read_text())
args.out.mkdir(parents=True,exist_ok=True)
wanted=list(reversed(data['wanted']))
entry=re.compile(rb'([0-7]+) ([^\x00]+)\x00(.{20})',re.DOTALL)
dirs=('proofs','reductions')
def run_batch(batch):
    with tempfile.TemporaryDirectory(prefix='oma-compact-heads-',dir='/dev/shm') as tmp:
        subprocess.run(['git','init','--bare','-q',tmp],check=True)
        git=['git','-c','pack.threads=1','-c','index.threads=1','-c','core.packedGitWindowSize=8m','-c','core.deltaBaseCacheLimit=4m','--git-dir='+tmp]
        subprocess.run(git+['remote','add','origin','https://github.com/lefttosolve2/open-math-agents.git'],check=True)
        refs=sorted({data['baseline'],*(sha for _,sha in batch)})
        subprocess.run(git+['fetch','--quiet','--no-tags','--no-auto-maintenance','--no-write-fetch-head','--depth=1','--filter=blob:none','origin','--stdin'],input=('\n'.join(refs)+'\n').encode(),timeout=190,check=True)
        p=subprocess.Popen(git+['cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        def obj(sha,kind):
            p.stdin.write(sha.encode()+b'\n')
            p.stdin.flush()
            fields=p.stdout.readline().split()
            assert len(fields)==3 and fields[1]==kind
            raw=p.stdout.read(int(fields[2]))
            assert p.stdout.read(1)==b'\n'
            return raw
        def directories(sha):
            root=obj(sha,b'commit').split(b'\n',1)[0].split()[1].decode()
            tree=obj(root,b'tree')
            return {m[2].decode():m[3].hex() for m in entry.finditer(tree) if m[1]==b'40000' and m[2] in (b'proofs',b'reductions')}
        family=args.family.encode() if args.family else None
        def leaves(sha):
            raw=obj(sha,b'tree')
            if family:
                marker=b'100644 '+family
                start=0
                while (pos:=raw.find(marker,start))>=0:
                    end=raw.index(b'\0',pos)
                    yield raw[pos+7:end],raw[end+1:end+21]
                    start=end+21
            else:
                for m in entry.finditer(raw):
                    if m[1]==b'100644' and m[2].endswith(b'.lean'):
                        yield m[2],m[3]
        baseline=directories(data['baseline'])
        masks=defaultdict(int)
        checked=[]
        for i,(n,sha) in enumerate(batch):
            ds=directories(sha)
            checked.append([n,sha,ds])
            for d,oid in ds.items():
                if oid!=baseline.get(d):
                    masks[(d,oid)]|=1<<i
        diffs={}
        for d,base_tree in baseline.items():
            base=dict(leaves(base_tree)) if family else None
            for (directory,oid),mask in masks.items():
                if directory!=d:continue
                if family:
                    changes=((path,blob) for path,blob in leaves(oid) if base.get(path)!=blob)
                else:
                    raw=subprocess.check_output(git+['diff-tree','--no-renames','--no-commit-id','--no-abbrev',
                        '--diff-filter=AM','-r','-z',base_tree,oid,'--'])
                    fields=raw.split(b'\0')
                    assert fields.pop()==b'' and len(fields)%2==0
                    changes=((fields[i+1],bytes.fromhex(fields[i].split()[3].decode()))
                        for i in range(0,len(fields),2) if fields[i+1].endswith(b'.lean'))
                for path,blob in changes:
                    key=(d+'/'+path.decode(),blob.hex())
                    diffs[key]=diffs.get(key,0)|mask
        p.stdin.close()
        assert p.wait()==0
        return {'baseline':data['baseline'],'heads':checked,'paths':[[path,blob,format(bits,'x')] for (path,blob),bits in sorted(diffs.items())]}
chunks=[wanted[i:i+32] for i in range(0,len(wanted),32)]
for idx in range(args.first,len(chunks),args.step):
    filename=args.out/f'{idx:03}.json.gz'
    if filename.exists():continue
    result=run_batch(chunks[idx])
    temp=filename.with_suffix('.tmp')
    with gzip.open(temp,'wt',compresslevel=4) as f: json.dump(result,f,separators=(',',':'))
    temp.replace(filename)
    print(idx,len(result['heads']),len(result['paths']),flush=True)
