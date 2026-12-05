"""Apply one already-owned W124 heartbeat with the published dual-registry protocol."""
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

TASK = "support-7539accd38e1c1da72cf9f68ef53e9a2f13d3ff5d6f41d511065173c5b4e8a7f"
RUN = "w124-mo460505-directions-20261205t0758z"
CHECK = "research/math-fleet/workers/w124/directions/gluing/Packing114.lean"
PRIMARY = "research/agent-operations/CONTROL.json"
LEGACY = "research/math-fleet/CONTROL.json"

def git(*args, data=None):
    return subprocess.check_output(["git",*args], input=data)

def head(name):
    return git("ls-remote","--heads","origin","refs/heads/"+name).decode().split()[0]

def blob(commit,path):
    return git("rev-parse",commit+":"+path).decode().strip()

def apply():
    checkpoint=head("research/math-fleet/w124")
    for attempt in range(8):
        current=head("agent-operations");old=head("math-fleet-control");main=head("main")
        git("fetch","--no-tags","--depth=1","--filter=blob:none","origin",current,old,main,checkpoint)
        assert git("cat-file","-t",checkpoint+":"+CHECK).strip()==b"blob"
        planner=blob(main,"tools/agent_claims.py")
        if planner!="03eace2012e8420453fafd4702a0f93d5927b545":
            raise RuntimeError("Current planner changed; review and pin the new revision")
        with tempfile.TemporaryDirectory() as directory:
            p=Path(directory)
            for file,revision,path in [('state',current,PRIMARY),('legacy',old,LEGACY),('planner.py',main,'tools/agent_claims.py')]:
                (p/file).write_bytes(git("show",revision+":"+path))
            state=json.loads((p/'state').read_bytes())['tasks']['cleanup:'+TASK]
            if state.get('run_id')!=RUN or state.get('generation')!=1:
                print('Lease already transferred; retained immutable checkpoint',checkpoint);return
            now=datetime.datetime.now(datetime.timezone.utc).isoformat()
            action=dict(track='cleanup',task=TASK,run_id=RUN,generation=1,op='heartbeat',now=now,
                        checkpoint=dict(commit=checkpoint,path=CHECK))
            (p/'action').write_text(json.dumps(action))
            plan=json.loads(subprocess.check_output(['python3','-B',p/'planner.py','--action',p/'action',
                '--state',p/'state','--head',current,'--blob',blob(current,PRIMARY),'--legacy-state',p/'legacy',
                '--legacy-head',old,'--legacy-blob',blob(old,LEGACY)]))
            if not plan['changed']:return
            content=plan['content'].encode()
            buf=git('hash-object','-w','--stdin',data=content).decode().strip()
            assert buf==plan['new_blob']
            tree=buf
            names=PRIMARY.split('/')
            for level in reversed(range(len(names))):
                prefix='/'.join(names[:level]); target=current+(':'+prefix if prefix else '^{tree}')
                rows=git('ls-tree','-z',target).split(b'\0'); name=names[level].encode()
                found=False
                for ix,row in enumerate(rows):
                    if row and row.split(b'\t',1)[1]==name:
                        mode,typ,_=row.split(b'\t')[0].split();rows[ix]=mode+b' '+typ+b' '+tree.encode()+b'\t'+name
                        found=True
                assert found
                tree=git('mktree','-z','--missing',data=b'\0'.join(rows)).decode().strip()
            commit=git('commit-tree',tree,'-p',current,'-m','MO460505: checkpoint the positive packing and exact local gluings').decode().strip()
            if head('math-fleet-control')!=old or head('agent-operations')!=current:continue
            push=subprocess.run(['git','push','origin',commit+':refs/heads/agent-operations'])
            if push.returncode:continue
            live=head('agent-operations');git('fetch','--depth=1','--filter=blob:none','origin',live)
            target='cleanup:'+TASK
            assert git('show',commit+':'+PRIMARY)==content
            assert json.loads(git('show',live+':'+PRIMARY))['tasks'][target]==json.loads(content)['tasks'][target]
            print('Lease checkpoint',commit,checkpoint);return
    raise RuntimeError("Concurrent registry changes prevented this bounded attempt")
if __name__=='__main__':apply()
