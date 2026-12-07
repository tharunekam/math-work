"""Bundle the complete primary exclusion and verify every recorded bounded frontier."""
import base64,hashlib,json
from pathlib import Path
import subprocess,sys,tempfile,zlib
from argparse import ArgumentParser
srcs=("unpointed-option-zero-resumption.log","unpointed-sibling-four.log","pair-ab-frontier.log","pair-ab-deep-b.log","pair-ab-deep-c.log")
raw_sha="fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7"

def digest(b):return hashlib.sha256(b).hexdigest()
def replay(base,instance,out):
    if digest(instance.read_bytes())!=raw_sha:raise ValueError('unexpected catalogue')
    subprocess.run([sys.executable,str(base/'save-unpointed-frontier.py'),'--input',str(instance),
                    '--first-zero',str(base/srcs[0]),'--first-one',str(base/srcs[1]),
                    *sum((['--log',str(base/x)] for x in srcs[2:]),[]),'--out',str(out)],check=True)
    state=json.loads(out.read_bytes())
    if not (state['complete'] and not state['remaining_prefixes'] and not state['positive']
            and state['closed_immediate_choices']==list(range(86)) and state['nodes']==23458649):
        raise ValueError('subtree is not a complete exclusion')
    return state

def main():
    p=ArgumentParser();p.add_argument('action',choices=['create','check']);p.add_argument('archive',type=Path);p.add_argument('catalogue',type=Path)
    a=p.parse_args();instance=a.catalogue.resolve()
    if a.action=='create':
        root=Path(__file__).resolve().parent
        with tempfile.TemporaryDirectory() as tmp:
            state=replay(root,instance,Path(tmp)/'final.json')
        files={}
        for n in (*srcs,'save-unpointed-frontier.py'):
            b=(root/n).read_bytes()
            files[n]={'sha256':digest(b),'bytes':len(b),'zlib_base64':base64.b64encode(zlib.compress(b,9)).decode()}
        data={'condition':'sample 323 D112=1637; every native obligation; marked hosts 15763/808 and 51691/106 simultaneously selected',
              'source_sha256':'52400b49e78d2e2eda9c5b03302bf9fa5192f2f9672a996b4b5f1e7d262de210',
              'instance_sha256':raw_sha,'nodes_excluding_parent':state['nodes'],'dead_leaves':state['dead_leaves'],
              'completed_tasks':state['finished_tasks'],'immediate_choices':86,'remaining':[],'witnesses':[],
              'files':files}
        a.archive.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
        return
    data=json.loads(a.archive.read_bytes())
    if set(data['files'])!=set((*srcs,'save-unpointed-frontier.py')):raise ValueError('unexpected archive scope')
    with tempfile.TemporaryDirectory() as tmp:
        base=Path(tmp)
        for n,record in data['files'].items():
            b=zlib.decompress(base64.b64decode(record['zlib_base64'],validate=True))
            if digest(b)!=record['sha256'] or len(b)!=record['bytes']:raise ValueError('damaged receipt')
            (base/n).write_bytes(b)
        state=replay(base,instance,base/'final.json')
        assert (state['nodes'],state['dead_leaves'],state['finished_tasks'])==(data['nodes_excluding_parent'],data['dead_leaves'],data['completed_tasks'])
        print('Complete:',state['nodes'],'descendant nodes;',state['dead_leaves'],'dead leaves;',state['finished_tasks'],'unique tasks; all 86 immediate choices excluded.')
if __name__=='__main__':main()
