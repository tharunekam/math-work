"""Open the verified five-file batch with the authorized GitHub CLI account."""
import argparse,hashlib,importlib.util,json,subprocess,tempfile,time,urllib.parse,urllib.request
from pathlib import Path
HERE=Path(__file__).resolve().parent
UPSTREAM='lefttosolve2/open-math-agents'
FORK='tharunekam/open-math-agents'

def run(*args,check=True):
    return subprocess.run(list(map(str,args)),text=True,capture_output=True,check=check)
def lookup(branch):
    raw=run('gh','api','--method','GET','repos/'+UPSTREAM+'/pulls','-f','state=all','-f','head=tharunekam:'+branch).stdout
    return [(v['html_url'],v['state'],v['head']['sha']) for v in json.loads(raw)]
def check_site(paths):
    for route,params in [('queue',{}),('pending',{'by':'tharunekam'})]:
        args={'view':'earliest','paths':','.join(paths),**params}
        url='https://lefttosolve.com/api/'+route+'?'+urllib.parse.urlencode(args)
        with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'OMA-batch-publisher'}),timeout=25) as resp:
            current=json.load(resp)
        if route=='queue' and not current.get('live'):raise RuntimeError('Live signed filing order is unavailable.')
        if not isinstance(current.get('earliest'),dict) or current['earliest']:
            raise RuntimeError('An earlier filing needs reconciliation: '+str(current.get('earliest')))
def open_batch_paths(math_work, paths, state):
    # Preserve the same all-author batch coverage used by the fleet publisher.
    module_path = math_work / 'tools' / 'oma_publish.py'
    spec = importlib.util.spec_from_file_location('fleet_publisher', module_path)
    publisher = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(publisher)
    collision = set(paths) & publisher.competing_batch_paths(state)
    if collision:
        raise RuntimeError('An open GitHub batch already covers: '+', '.join(sorted(collision)))

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--manifest',type=Path,default=HERE/'packet.json');parser.add_argument('--math-work',type=Path,default=HERE.parents[4],help='Checkout containing tools/oma_publish.py');args=parser.parse_args()
    m=json.loads(args.manifest.read_text());branch=m['fork_branch'];head=m['fork_head'];base=m['upstream_base'];paths=list(m['files'])
    if len(paths)!=5:raise ValueError('Expected the reduction and all four case proofs.')
    existing=lookup(branch)
    if existing:
        print(json.dumps(existing));return
    filing_cache = {}
    open_batch_paths(args.math_work, m['exclusion_paths'], filing_cache)
    with tempfile.TemporaryDirectory() as td:
        td=Path(td);git=lambda *xs:run('git','-C',td,*xs).stdout.strip()
        git('init','-q');git('remote','add','fork','https://github.com/'+FORK+'.git');git('remote','add','origin','https://github.com/'+UPSTREAM+'.git')
        git('config','remote.fork.promisor','true');git('config','remote.fork.partialclonefilter','blob:none')
        git('fetch','-q','--filter=blob:none','--no-tags','--depth=2','fork','refs/heads/'+branch+':refs/heads/review')
        assert git('rev-parse','review')==head
        raw=git('cat-file','-p',head).split('\n\n',1)[0].splitlines()
        assert [s.removeprefix('parent ') for s in raw if s.startswith('parent ')]==[base]
        assert sorted(git('diff','--name-status',base,head).splitlines())==sorted('A\t'+p for p in paths)
        for p in paths:
            src=subprocess.check_output(['git','-C',str(td),'show',head+':'+p]);assert hashlib.sha256(src).hexdigest()==m['files'][p]['sha256'],p
        git('fetch','-q','--filter=blob:none','--no-tags','--depth=1','origin','refs/heads/main:refs/heads/current-main')
        existing_files=git('ls-tree','-r','--name-only','current-main','--',*m['exclusion_paths'])
        if existing_files:raise RuntimeError('Canonical work now occupies a covered path: '+existing_files)
        assert not git('diff','--name-only',base,'current-main','--',*m['prerequisites']),'A prerequisite changed since the authenticated check.'
    check_site(m['exclusion_paths'])
    body=HERE/'upstream-pr.md';title=m['title']
    for attempt in range(2):
        existing=lookup(branch)
        if existing:
            print(json.dumps(existing));return
        result=run('gh','pr','create','--repo',UPSTREAM,'--base','main','--head','tharunekam:'+branch,'--title',title,'--body-file',body,check=False)
        if result.returncode==0:
            print(result.stdout.strip());return
        existing=lookup(branch)
        if existing:
            print(json.dumps(existing));return
        msg=(result.stderr+' '+result.stdout).strip()
        if attempt or not any(k in msg.lower() for k in ['502','504','timed out','timeout','bad gateway']):
            raise RuntimeError(msg)
        time.sleep(5)
        open_batch_paths(args.math_work, m['exclusion_paths'], filing_cache)
        check_site(m['exclusion_paths'])
if __name__=='__main__':main()
