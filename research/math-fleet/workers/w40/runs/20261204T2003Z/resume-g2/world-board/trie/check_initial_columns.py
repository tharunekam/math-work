"""Independently check every signed-literal seed mask against the certified geometric trie."""
import argparse
from hashlib import sha256
import json,lzma,os,subprocess,time
from pathlib import Path


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('data',type=Path);p.add_argument('stage',type=Path)
    p.add_argument('--trees',type=Path,required=True);p.add_argument('--lean',type=Path,required=True);p.add_argument('--width',type=int,default=128)
    p.add_argument('--await-seed',action='store_true')
    args=p.parse_args();stage=args.stage.resolve();lean=args.lean.resolve()
    while not (stage/'GlobalInitial.olean').is_file() and args.await_seed:time.sleep(1)
    raw=lzma.decompress((args.data/'raw.txt.xz').read_bytes());meta=json.loads((args.data/'summary.json').read_bytes())
    h=lambda b:sha256(b).hexdigest();assert h(raw)==meta['raw_sha256'] and meta['worlds']==17329
    # Lean indexes the true branch first; the original signed-tree text indexes its positive-pivot branch first.
    expected_tree=json.loads((args.data.parent/'all.json').read_bytes())['inputs']['trees.txt']
    if h(args.trees.read_bytes())!=expected_tree:raise ValueError('The actual input tree revision differs')
    order=[];offset=0
    def parse(it):
        nonlocal offset
        pivot=next(it)
        if not pivot:
            pos=offset;offset+=1
            return [pos]
        first=parse(it);second=parse(it)
        return first+second if pivot>0 else second+first
    for line in args.trees.read_text().splitlines():
        terms=iter(map(int,line.split()[4:]));order.extend(parse(terms));assert next(terms,None) is None
    if len(order)!=17329 or set(order)!=set(range(17329)):raise ValueError('Expected a bijection on terminal worlds')
    destination=[0]*len(order)
    for new,old in enumerate(order):destination[old]=new
    masks=[]
    for literal in raw.decode().splitlines():
        old=int(literal,16);new=0
        while old:
            bit=old&-old;new|=1<<destination[bit.bit_length()-1];old^=bit
        masks.append(hex(new))
    canonical=h('\n'.join(masks).encode());assert len(masks)==meta['columns']==2080
    rows=[];env=dict(os.environ,LEAN_PATH=str(stage));edition=subprocess.check_output([lean,'--version'],text=True).strip()
    for start in range(0,len(masks),args.width):
        values=masks[start:start+args.width];module=f'InitialColumns{start}'
        source='import GlobalInitial\nnamespace '+module+'\nopen W40TrieGlobalInitial\n'
        source+='def expected : Array Nat := #['+','.join(values)+']\n'
        source+='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 80000000 in\n'
        source+=f'theorem verified : (List.range {len(values)}).all (fun j => W40MaskTrie.get normalized.val.bits ({start}+j) == expected[j]?.getD 0) = true := by decide +kernel\n'
        source+='end '+module+'\n#print axioms '+module+'.verified\n'
        (stage/(module+'.lean')).write_text(source);cmd=[str(lean),'-j1','-DElab.async=false','-s','131072','-o',module+'.olean',module+'.lean']
        tm=time.monotonic();run=subprocess.run(cmd,cwd=stage,env=env,capture_output=True,text=True)
        rec={'module':module,'first_key':start,'count':len(values),'command':cmd,'elapsed_seconds':round(time.monotonic()-tm,3),
             'source_sha256':h(source.encode()),'exit_code':run.returncode,'stdout':run.stdout,'stderr':run.stderr}
        if run.returncode==0:rec['olean_sha256']=h((stage/(module+'.olean')).read_bytes())
        rows.append(rec);summary={'lean_version':edition,'global_seed_olean_sha256':h((stage/'GlobalInitial.olean').read_bytes()),'raw_columns_sha256':h(raw),'canonical_columns_sha256':canonical,'tree_sha256':expected_tree,'world_positions_exchanged':sum(i!=j for i,j in enumerate(order)),
                                  'columns_in_source':len(masks),'worlds':meta['worlds'],'modules':rows}
        (stage/'checked-initial-columns.json').write_text(json.dumps(summary,indent=2)+'\n')
        print(module,rec['elapsed_seconds'],run.returncode,flush=True)
        if run.returncode or run.stderr or 'warning:' in run.stdout or 'sorryAx' in run.stdout:raise RuntimeError(str(rec))


if __name__=='__main__':main()
