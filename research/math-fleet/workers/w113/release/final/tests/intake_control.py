"""Replay the central intake builder on the first five real H1 source/receipt pairs."""
import argparse,base64,io,json,tarfile,tempfile,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from publisher_intake import add_verified,digest
from batch_plan import make_plan

def main(pilot,accepted,receipts):
    packet=json.loads(pilot.read_bytes());upper=json.loads(accepted.read_bytes())
    evidence=json.loads(receipts.read_bytes())['sources'];files=packet['files']
    plan=make_plan(files,[],upper['theorem'])
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);root=tmp/'sources';root.mkdir()
        with tarfile.open(fileobj=io.BytesIO(base64.b64decode(packet['archive'])),mode='r:xz') as archive:
            archive.extractall(root,filter='data')
        rows={}
        for r in evidence:
            t=r['source'];a=upper['files'][t];raw=base64.b64decode(r['raw_zip_base64'])
            assert r['source_sha256']==files[t]==a['sha256'] and r['sha256']==digest(raw)==a['artifact_sha256']
            (tmp/(str(a['artifact_id'])+'.zip')).write_bytes(raw)
            rows[t]={'sha256':files[t],'zip_id':a['artifact_id'],'zip_sha256':'sha256:'+a['artifact_sha256'],'run':a['github_run']}
        old={'version':1,'files':[]};changes={}
        args=(rows,root,tmp,upper['upstream_checker'],'fa2470480cf505e98a512c7e609716efcbf2fabf',changes.__setitem__)
        added,_=add_verified(old,plan,{},*args)
        assert len(added)==5 and len(changes)==10
        for row in old['files']:
            verdict=json.loads(changes[row['receipt']])
            assert verdict['prerequisite'] and verdict['file']==row['path'] and row['checked_against']==upper['upstream_checker']
        assert add_verified(old,plan,{},*args)==([],[])
        masked={'files':[]}
        active={plan[0]['id']:{'status':'SUBMITTED'}}
        added2,known=add_verified(masked,plan,active,*args)
        assert set(added2)==set(added)-set(plan[0]['paths']) and set(known)==set(plan[0]['paths'])
        first=rows[added[0]];first['zip_sha256']='sha256:'+('0'*64)
        try:add_verified({'files':[]},plan,{},*args)
        except ValueError as e:assert 'archive differs' in str(e)
        else:raise AssertionError('changed raw zip was accepted')
        print(json.dumps({'source_files':len(added),'source_and_verdict_blobs':len(changes),'original_checker_run':47495300516,
          'already_enrolled_idempotent':True,'already_submitted_group_skipped':True,'altered_original_zip_rejected':True,
          'registered_prerequisites_checked':len(old['files'])},indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('pilot',type=Path);p.add_argument('original_index',type=Path);p.add_argument('raw_receipts',type=Path)
    a=p.parse_args();main(a.pilot,a.original_index,a.raw_receipts)
