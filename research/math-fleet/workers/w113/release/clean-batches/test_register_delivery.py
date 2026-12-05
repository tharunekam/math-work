"""Exercise the release registration parser with the previously accepted, unchanged W113 part-002 packet."""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import zipfile

import register_delivery as r

def run(registration,plan_dir,output):
    c=r.c;part='part-002';index=json.loads((registration/(part+'-index.json')).read_bytes())
    origin=registration/(part+'.tar.xz');files=json.loads((plan_dir/'files.json').read_bytes());plan=json.loads((plan_dir/'batches.json').read_bytes())
    assert r.filehash(origin)=='6109a59a6f11a678521fa98fdebfed84adda5c8cbf6d9e903b6f80be67269f25'
    assert r.filehash(registration/(part+'-index.json'))=='06cfcb053b70d38314ffab3b05620a73bd188bd554c0033fe93749c2c54e8781'
    c.registration({'part':part,'index_sha256':r.filehash(registration/(part+'-index.json')),'packet_sha256':r.filehash(origin)},plan[1],files,registration/(part+'-index.json'))
    rejected={}
    def reject(name,operation):
        try:operation()
        except (ValueError,KeyError,zipfile.BadZipFile,subprocess.SubprocessError) as e:rejected[name]=str(e)
        else:raise AssertionError('negative control escaped: '+name)
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp);repo=work/'repo';repo.mkdir()
        g=lambda *args:subprocess.check_output(['git','-C',str(repo),*args])
        g('init','--quiet');g('config','user.name','fixture');g('config','user.email','fixture@example.invalid')
        commit=lambda msg:(g('add','.'),g('commit','--quiet','-m',msg),g('rev-parse','HEAD').decode().strip())[-1]
        root=repo/r.DELIVERY
        def emit(rel,b,limit):
            dst=root/rel;dst.parent.mkdir(parents=True,exist_ok=True)
            if len(b)<=limit:dst.write_bytes(b);return
            chunks=[]
            for i,off in enumerate(range(0,len(b),limit)):
                p=rel+f'.part{i:03}';chunk=b[off:off+limit];(root/p).write_bytes(chunk)
                chunks.append({'path':r.DELIVERY+p,'bytes':len(chunk),'sha256':c.digest(chunk)})
            (root/(rel+'.parts.json')).write_bytes(r.encode({'path':r.DELIVERY+rel,'reassemble':'concatenate parts in order','bytes':len(b),'sha256':c.digest(b),'parts':chunks}))
        sources={};original={};meta={};tested={}
        with tarfile.open(origin,'r:xz') as tf:
            for p in plan[1]['paths']:
                raw=tf.extractfile('sources/'+p).read();emit('upstream-files/'+p,raw,75000)
            for key,info in index['original_artifacts'].items():
                k=int(key);raw=tf.extractfile(info['path']).read();emit('receipt-zips/'+key+'.zip',raw,4000);original[k]=raw
                meta[k]={'id':k,'name':info['name'],'size_in_bytes':len(raw),'digest':'sha256:'+info['sha256'],
                         'workflow_run':{'id':info['github_run'],'head_sha':info['workflow_head']}}
            for p,row in index['source_files'].items():
                aid=row['artifact_id'];prefix=row['receipt_member'].removesuffix('verdict.json')
                with zipfile.ZipFile(io.BytesIO(original[aid])) as z:cmd=z.read(prefix+'command.txt').decode().split()
                tested[p]={'sha256':files[p],'command':cmd,'run':meta[aid]['workflow_run']['id'],'zip_id':aid,'zip_sha256':meta[aid]['digest']}
        # This fixture's outer lane is new. Its embedded original GitHub ZIPs and all their bytes are genuine.
        targets=[];ids=[]
        for p in plan[1]['paths']:
            k=tested[p]['zip_id']
            if k not in ids:ids.append(k);targets.append(p)
            if len(ids)==3:break
        prior={}
        for p in targets:
            row=tested[p];a=meta[row['zip_id']]
            prior[p]=dict(row,original_archive={'id':a['id'],'run':row['run'],'sha256':a['digest'],'bytes':a['size_in_bytes']})
        def wrapper(replace=None):
            buf=io.BytesIO()
            with zipfile.ZipFile(buf,'w') as z:
                z.writestr('targets.txt','\n'.join(targets)+'\n');z.writestr('manifest.json',r.encode({p:files[p] for p in targets}))
                z.writestr('prior-official.json',r.encode(prior))
                for k in ids:z.writestr(f'original-receipts/{k}.zip',original[ids[1]] if k==replace else original[k])
            return buf.getvalue()
        aid=999990001;composite=wrapper();emit('receipt-zips/'+str(aid)+'.zip',composite,6000)
        reg={'id':aid,'sha256':'sha256:'+c.digest(composite),'bytes':len(composite),'targets':targets}
        meta[aid]={'workflow_run':{'id':999990002},'size_in_bytes':len(composite),'digest':reg['sha256']}
        m={'run':999990002,'tested_paths':tested,'current_checker_zips':[reg]}
        sha=commit('fixture with actual part002 sources and original receipt ZIPs')
        store=r.RegisteredFiles(repo,sha,r.DELIVERY,work/'restored')
        subset={p:files[p] for p in plan[1]['paths']}
        for p in subset:sources[p]=store.get('upstream-files/'+p)
        rows,archives=r.receipt_map(subset,m,sources,store,meta)
        wrapper_audit=r.verify_wrappers(m,files,meta,store)
        assert set(rows)==set(subset) and len(archives)==7 and list(wrapper_audit.values())[0]['deferred']==3
        one=r.packet(plan[1],files,rows,sources,archives,index['checker_base'],work/'one')
        two=r.packet(plan[1],files,rows,sources,archives,index['checker_base'],work/'two')
        assert one==two and one['sha256']==r.filehash(origin) and one['index_sha256']==r.filehash(registration/(part+'-index.json'))
        # Reseal the outer ZIP's metadata so the rejection exercises the nested originals.
        altered=wrapper(ids[0]);reg2={**reg,'bytes':len(altered),'sha256':'sha256:'+c.digest(altered)}
        for p in list((root/'receipt-zips').glob(str(aid)+'.zip*')):p.unlink()
        emit('receipt-zips/'+str(aid)+'.zip',altered,6000);bad=commit('test substituted nested original bytes')
        badmeta={**meta,aid:{**meta[aid],'size_in_bytes':len(altered),'digest':reg2['sha256']}}
        reject('restamped outer ZIP with substituted original',lambda:r.verify_wrappers({**m,'current_checker_zips':[reg2]},files,badmeta,r.RegisteredFiles(repo,bad,r.DELIVERY,work/'bad-wrap')))
        piece=next((root/'upstream-files').rglob('*.part000'));logical=str(piece.relative_to(root))[:-8];original_piece=piece.read_bytes()
        piece.write_bytes(b'\0'+original_piece[1:]);wrong=commit('bad Git part with unchanged checksum descriptor')
        reject('changed source segment',lambda:r.RegisteredFiles(repo,wrong,r.DELIVERY,work/'bad-part').get(logical))
        piece.write_bytes(original_piece)
        desc=root/(logical+'.parts.json');old=desc.read_bytes();descriptor=json.loads(old);descriptor['parts'].reverse();desc.write_bytes(r.encode(descriptor))
        swapped=commit('reversed parts in ordered manifest')
        reject('reordered authenticated segment descriptors',lambda:r.RegisteredFiles(repo,swapped,r.DELIVERY,work/'bad-order').get(logical))
        desc.write_bytes(old);(root/logical).write_bytes(b'shadow');shadow=commit('ambiguous dual layout')
        reject('ambiguous raw and multipart representations',lambda:r.RegisteredFiles(repo,shadow,r.DELIVERY,work/'bad-layout').get(logical))
        q=targets[0];qid=tested[q]['zip_id']
        buf=io.BytesIO()
        with zipfile.ZipFile(io.BytesIO(original[qid])) as src,zipfile.ZipFile(buf,'w') as dst:
            exit_name=rows[q]['receipt_member'].removesuffix('verdict.json')+'exit-code.txt'
            for f in src.namelist():dst.writestr(f,b'1\n' if f==exit_name else src.read(f))
        with zipfile.ZipFile(buf) as z:reject('nonzero native exit with preserved positive verdict label',lambda:r.original_row(q,sources[q].read_bytes(),z,tested[q]))
        reject('one missing from the 654 registered assertions',lambda:r.table({'official_files':dict(list(files.items())[1:]),'tested_paths':files},plan,files))
        reject('registered theorem absent',lambda:r.positive_h1({'full_H1':{},'run':1,'worker_commit':'a'*40,'upstream_base':'b'*40},{},origin,{}))
        tables=work/'tables';tables.mkdir();r.batch_plan.write_packets(tables,plan,r.ROOT,1,index['checker_base'],{p:{'sha256':v} for p,v in files.items()})
        count=0
        for b in plan:
            text=(tables/'batches'/b['id']/'PR-body.md').read_text()
            for p in b['paths']:assert '| '+chr(96)+p+chr(96)+' | '+chr(96)+files[p]+chr(96)+' |' in text;count+=1
        assert count==654
        result={'fixture':True,'full_delivery_claimed':False,'original_registration':'ff7880f0e8bb40f0382e01675fa9de77b3ecf2b9',
                'real_part':part,'original_paths':len(rows),'original_zips':len(archives),'restored_index_sha256':one['index_sha256'],
                'restored_packet_sha256':one['sha256'],'bit_identical_to_original':True,'second_build_identical':True,'exact_table_paths':count,
                'real_source_bytes':sum(f.stat().st_size for f in sources.values()),'full_plan_parts':len(plan),
                'transport_fixture':{'outer_zip_is_fixture':True,'genuine_embedded_original_ids':ids,'checked_nested_paths':targets},
                'negative_controls':rejected}
        c.dump(output,result);print(json.dumps(result))
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ('registration','plan','out'):ap.add_argument(n,type=Path)
    args=ap.parse_args();run(args.registration,args.plan,args.out)
