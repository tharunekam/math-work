"""Strict native compilation and independent kernel replay for disjoint original seed-25 modules."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from hashlib import sha256
import argparse
import json
import os
from pathlib import Path
import resource
import subprocess
import time


def run_one(module, base, expected, memory):
    src = base/'sources'/(module+'.lean')
    out = base/'build'; raw = base/'raw'
    data = src.read_bytes()
    assert sha256(data).hexdigest() == expected[module]
    (out / src.name).write_bytes(data)
    receipt_path = raw / (module + '.json')
    if receipt_path.is_file():
        old = json.loads(receipt_path.read_text())
        obj = out / (module + '.olean')
        if old.get('complete') and old['source_sha256'] == expected[module] and obj.is_file() and old['object_sha256'] == sha256(obj.read_bytes()).hexdigest():
            return module
    receipt = {'module': module, 'source_sha256': expected[module], 'stages': [], 'complete': False}
    for stage, args in [
        ('compiler', ['lean','--root=.','-j1',f'-M{memory}','-DElab.async=false','-DwarningAsError=true','-o',module+'.olean',src.name]),
        ('kernel', ['leanchecker','-v',module])]:
        t = time.monotonic(); start = datetime.now(timezone.utc).isoformat()
        log = raw / (module+'.'+stage+'.log')
        # wait4 returns the resource usage of this specific child even during parallel runs.
        with log.open('wb') as stream:
            proc = subprocess.Popen(args, cwd=out, stdout=stream, stderr=subprocess.STDOUT)
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        body = log.read_bytes()
        receipt['stages'].append({'stage':stage,'argv':args,'utc':start,'seconds':round(time.monotonic()-t,3),
            'exit':proc.returncode,'max_rss_kib':usage.ru_maxrss,'log_sha256':sha256(body).hexdigest(),'output':body.decode()})
        receipt_path.write_text(json.dumps(receipt,indent=2)+'\n')
        print(module, stage, proc.returncode, receipt['stages'][-1]['seconds'], usage.ru_maxrss, flush=True)
        if proc.returncode or b'sorryAx' in body:
            raise RuntimeError(module+' '+stage+': '+body.decode()[:1600])
    receipt['object_sha256'] = sha256((out/(module+'.olean')).read_bytes()).hexdigest()
    receipt['complete'] = True
    receipt_path.write_text(json.dumps(receipt,indent=2)+'\n')
    return module


if __name__ == '__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory',type=Path)
    cli.add_argument('phase',choices=['data','result','assembly'])
    cli.add_argument('indices',type=int,nargs='*')
    cli.add_argument('--jobs',type=int,default=1)
    cli.add_argument('--memory',type=int,default=2200)
    args=cli.parse_args()
    base=args.directory.resolve()
    j=json.loads((base/'adaptive-seed-25.json').read_text())
    modules=(['Owner36AdaptiveSeed25'] if args.phase=='assembly' else
             [j['groups'][i][args.phase] for i in (args.indices if args.indices else range(23))])
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        tasks=[ex.submit(run_one,m,base,j['modules'],args.memory) for m in modules]
        for task in as_completed(tasks):task.result()
