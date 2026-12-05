"""Exercise immutable storage using the original 16-source registered packet."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

from archive_clean_packet import BRANCH, call, persist
import clean_batch as cb

def test(packet, output):
    index=json.loads((packet/'part-002-index.json').read_bytes());group=index['batch']
    name=index['packet']['archive'];data=(packet/name).read_bytes()
    assert len(data)==index['packet']['bytes'] and cb.digest(data)==index['packet']['sha256']
    env=dict(os.environ,GIT_AUTHOR_NAME='Local verification fixture',GIT_COMMITTER_NAME='Local verification fixture',
             GIT_AUTHOR_EMAIL='fixture@example.invalid',GIT_COMMITTER_EMAIL='fixture@example.invalid')
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp);remote=d/'remote.git';repo=d/'working';sample=d/'packet'
        subprocess.check_call(['git','init','--bare','--quiet',remote])
        subprocess.check_call(['git','init','--quiet','-b',BRANCH,repo])
        call(repo,['remote','add','origin',str(remote)]);(repo/'unrelated').write_bytes(b'unchanged initial record\n')
        call(repo,['add','unrelated']);call(repo,['commit','--quiet','-m','Local structural fixture'],env=env)
        call(repo,['push','--quiet','origin','HEAD:refs/heads/'+BRANCH])
        sample.mkdir();(sample/name).write_bytes(data)
        (sample/'original-index.json').write_bytes((packet/'part-002-index.json').read_bytes())
        cb.dump(sample/'READY_FOR_PUBLISH.json',{'structural_fixture_only':True,'published':False})
        cb.dump(sample/'ready-entries.json',list(index['source_files']))
        with tarfile.open(packet/name) as t:
            for path in group['paths']:
                dest=sample/'evidence'/path;dest.parent.mkdir(exist_ok=True,parents=True)
                raw=t.extractfile('sources/'+path).read();assert cb.digest(raw)==index['source_files'][path]['source_sha256']
                dest.write_bytes(raw)
        fork='0'*40
        one=persist(repo,sample,group['id'],fork,part_size=32768)
        two=persist(repo,sample,group['id'],fork,part_size=32768)
        assert one['new'] and not two['new'] and one['commit']==two['commit']
        base=one['commit']+':'+one['path']+'/'
        parts=json.loads(call(repo,['show',base+name+'.parts.json']))
        assembled=b''.join(call(repo,['show',base+r['path']]) for r in parts['parts'])
        assert assembled==data and cb.digest(assembled)==parts['sha256'] and parts['bytes']==len(data)
        for row in parts['parts']:
            part=call(repo,['show',base+row['path']]);assert len(part)==row['bytes'] and cb.digest(part)==row['sha256']
        assert call(repo,['show',one['commit']+':unrelated'])==b'unchanged initial record\n'
        (sample/'original-index.json').write_bytes(b'changed original evidence')
        try:persist(repo,sample,group['id'],fork,part_size=32768)
        except ValueError as exc:rejected=str(exc)
        else:raise AssertionError('different packet replaced existing release')
        assert call(repo,['ls-remote','origin','refs/heads/'+BRANCH]).decode().split()[0]==one['commit']
        cb.dump(output,{'actual_source_files':len(group['paths']),'registered_original_zip_count':len(index['original_artifacts']),
            'reconstructed_packet_bytes':len(assembled),'reconstructed_packet_sha256':cb.digest(assembled),
            'multipart_pieces':len(parts['parts']),'transport_chunk_bytes':32768,'identical_retry':True,
            'different_packet_rejected':rejected,'unrelated_initial_blob_preserved':True,
            'wrote_only_disposable_local_git_remote':True,'public_submission_created':False})

if __name__=='__main__':
    import sys
    test(*(Path(p) for p in sys.argv[1:]))
