"""Continue the original #3031 donor subtree at its two verified possible support-0 signed tables."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

def path_for(folder,prefix):
    return folder / ("_".join("m%d-%d" % host for host in prefix)+".json")

def walk(folder,prefix,leaves,frontiers):
    file=path_for(folder,prefix)
    if not file.exists():
        frontiers.append(prefix)
        return False
    raw=file.read_bytes()
    result=json.loads(raw)
    if result["prefix"]!=[list(x) for x in prefix]:
        raise ValueError(f"inconsistent prefix in {file}")
    if "contradiction" in result or not result["remaining"]:
        leaves.append([prefix,hashlib.sha256(raw).hexdigest()])
        return True
    children=[prefix+((result['required'],row),) for row in result["remaining"]]
    closed=[walk(folder,child,leaves,frontiers) for child in children]
    return all(closed)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('data',type=Path)
    cli.add_argument('solver',type=Path)
    cli.add_argument('nodes',type=Path)
    cli.add_argument('--budget',type=int,default=24)
    a=cli.parse_args()
    if not 0<=a.budget<=256:raise ValueError("node budget out of bound")
    source=a.data/'projected'/'m19-3031.json'
    original=json.loads(source.read_bytes())
    if original['root']!=[19,3031] or original['required']!=0 or original['remaining']!=[549,831]:
        raise ValueError("the direct ancestor changed")
    a.nodes.mkdir(exist_ok=True)
    roots=[((19,3031),(0,k)) for k in original['remaining']]
    for n in range(a.budget+1):
        leaves=[];unprocessed=[]
        successes=[walk(a.nodes,p,leaves,unprocessed) for p in roots]
        checkpoint={'fixed':[7,1352],'root':[19,3031],'individually_closed_leaves':leaves,'unprocessed':unprocessed,
             'provisionally_empty':all(successes),'original_sha256':hashlib.sha256(source.read_bytes()).hexdigest()}
        tmp=a.nodes/'frontier.tmp';tmp.write_text(json.dumps(checkpoint,separators=(',',':'))+'\n')
        os.replace(tmp,a.nodes/'frontier.json')
        if not unprocessed or n==a.budget:break
        prefix=min(unprocessed,key=lambda p:(len(p),p))
        if len(prefix)>=35:
            raise ValueError("complete candidate native selection requires independent ambient verification")
        with tempfile.NamedTemporaryFile(mode='w') as req:
            req.write(' '.join(str(y) for x in prefix for y in x)+'\n');req.flush()
            subprocess.run([str(a.solver.resolve()),str(a.data.resolve()),req.name,str(a.nodes.resolve())],check=True)
        if not path_for(a.nodes,prefix).exists():raise ValueError("solver failed to save its proof")
    print(json.dumps({'nodes':len(list(a.nodes.glob('m*-*.json'))),'unprocessed':len(unprocessed),'leaves':len(leaves),'provisionally_empty':all(successes)}))

if __name__=='__main__':
    main()

