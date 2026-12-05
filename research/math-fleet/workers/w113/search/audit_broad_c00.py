"""Independent whole-tree audit of four immutable C00 endpoint producer rows, with a context-bound replay cache."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
import argparse,hashlib,json,lzma,shutil,sqlite3,subprocess,sys,tempfile,time
HERE=Path(__file__).resolve().parent
SEARCH=HERE if (HERE/'endpoint_frontier.py').is_file() else HERE.parent/'w113-endpoint/research/math-fleet/workers/w113/search'
sys.path.insert(0,str(SEARCH))
import endpoint_frontier as ep
import endpoint_cone_arithmetic as ar
from compile_hosted_cell import IndexedNodes

def enc(v):return json.dumps(v,sort_keys=True,separators=(',',':')).encode()
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def blob(p):
    h=hashlib.sha1(b'blob '+str(p.stat().st_size).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
    return h.hexdigest()
def repack(rows):return tuple(tuple(r) for r in rows)
@lru_cache(maxsize=32000)
def rational(x):return Fraction(x)
def audit(repo,ref,cache,temporary,output,archive=None):
    if sys.flags.optimize:raise ValueError('checks require assertions')
    repo=repo.resolve()
    def git(*args):return subprocess.check_output(['git','-C',str(repo),*args])
    head=git('rev-parse',ref+'^{commit}').decode().strip()
    cache.parent.mkdir(parents=True,exist_ok=True);output.parent.mkdir(parents=True,exist_ok=True);temporary.mkdir(parents=True,exist_ok=True)
    db=sqlite3.connect(cache);db.execute('CREATE TABLE IF NOT EXISTS leaves (bound BLOB PRIMARY KEY, endpoint INTEGER, policies INTEGER, density INTEGER) WITHOUT ROWID')
    checker=Path(ar.__file__);checker_sha=digest(checker);salt=hashlib.sha256(('w113-broad-c00-v1:'+checker_sha+':'+digest(Path(__file__))).encode()).digest()
    ar.Fraction=rational
    oldmul=ar.mul
    @lru_cache(maxsize=24000)
    def product(a,b):return oldmul(a,b)
    ar.mul=lambda a,b:product(tuple(a),tuple(b))
    with tempfile.TemporaryDirectory(dir=temporary,prefix='audit-material-') as td:
        place=Path(td);ep.load_inputs(place)
        from verify_endpoints import getbase
        frozen=ep.read_base(place,0);base=repack(frozen['base']);assert base==repack(getbase(0))
        table={p:(None,n) for p,n in frozen['nodes'].items()};pending=[];sources={};readers=[];source_counts={}
        for k in range(4):
            path=ep.state_file(0,k);oid=git('rev-parse',head+':'+str(path)).decode().strip()
            arc=place/f'{k}.xz';decoded=place/f'{k}.json'
            with arc.open('wb') as h:subprocess.run(['git','-C',str(repo),'cat-file','blob',oid],stdout=h,check=True)
            assert blob(arc)==oid
            with lzma.open(arc,'rb') as f,decoded.open('wb') as o:shutil.copyfileobj(f,o)
            rdr=IndexedNodes(decoded);readers.append(rdr);m=dict(rdr.metadata)
            m['nodes']={p:rdr.splits.get(p,{'kind':'endpoint_mixture'}) for p in rdr}
            ep.validate_partition(frozen,m,k);assert set(table).isdisjoint(rdr.offsets)
            sources[str(k)]={'blob':oid,'sha256':digest(arc),'nodes':len(rdr),'open_leaves':len(m['pending'])};pending+=m['pending']
            for p,offset in rdr.offsets.items():table[p]=(rdr,offset)
        def node(p):
            r,x=table[p];return x if r is None else r[p]
        assert len(set(pending))==len(pending)
        seed=hashlib.sha256(salt+enc(base)).digest();q=[('',base,seed)];seen=set();openpaths=set();counts=Counter();t=time.monotonic()
        while q:
            p,rows,s=q.pop()
            if p not in table:openpaths.add(p);continue
            assert p not in seen;seen.add(p);n=node(p);kind=n['kind']
            if kind=='split':
                assert type(n['mask']) is int and 0<n['mask']<8191
                row=tuple(2*((n['mask']>>k)&1)-1 for k in range(13))
                for b,v in (('0',tuple(-z for z in row)),('1',row)):q.append((p+b,rows+(v,),hashlib.sha256(s+bytes(k+1 for k in v)).digest()))
                counts['splits']+=1;continue
            bound=hashlib.sha256(s+hashlib.sha256(enc(n)).digest()).digest()
            verified=db.execute('SELECT endpoint,policies,density FROM leaves WHERE bound=?',(bound,)).fetchone()
            if verified is None:
                if kind=='empty':
                    ar.dual(rows,n['dual'],[-1]*13);verified=(0,0,0)
                else:
                    assert kind=='endpoint_mixture';density=0
                    for term in n['terms']:
                        assert rational(term[-1])>=0
                        if term[0]=='square':assert len(term[1])==13 and all(type(k) is int for k in term[1])
                        elif term[0]=='density':density+=int(rational(term[-1])>0)
                        else:assert type(term[0]) is int and type(term[1]) is int and 0<=term[0]<=term[1]<len(rows)
                    verified=(1,ar.endpoint(rows,n),density)
                db.execute('INSERT INTO leaves VALUES(?,?,?,?)',(bound,*verified));counts['fresh']+=1
            else:counts['reused']+=1
            e,np,d=verified;counts['endpoint']+=e;counts['empty']+=1-e;counts['policies']+=np;counts['positive_density']+=d
            if (counts['fresh']+counts['reused'])%500==0:
                db.commit();print('audited',counts['fresh']+counts['reused'],'fresh',counts['fresh'],'seconds',int(time.monotonic()-t),flush=True)
        db.commit();db.close();assert seen==set(table) and openpaths==set(pending)
        assert counts['splits']+1==counts['endpoint']+counts['empty']+len(pending)
        rawhash=hashlib.sha256();save=None;stage=None
        if archive and not pending:archive.parent.mkdir(parents=True,exist_ok=True);stage=archive.with_suffix('.tmp');save=lzma.open(stage,'wb',preset=2)
        def write(data):
            rawhash.update(data)
            if save is not None:save.write(data)
        write(b'{"base":'+enc(base)+b',"cell":0,"nodes":{')
        for i,p in enumerate(sorted(table)):write((b',' if i else b'')+enc(p)+b':'+enc(node(p)))
        write(b'},"pending":'+enc(pending)+b'}\n')
        if save:
            save.close();stage.replace(archive)
            with lzma.open(archive,'rb') as f:assert hashlib.file_digest(f,'sha256').digest()==rawhash.digest()
        for r in readers:r.close()
        result={'cell':0,'snapshot':head,'source_blobs':sources,'frozen_archive_sha256':ep.FROZEN_SHA,'generic_integer_checker_sha256':checker_sha,'context_bound_auditor_sha256':digest(Path(__file__)),'packet_sha256':rawhash.hexdigest(),'nodes':len(table),'split_nodes':counts['splits'],'closed_leaves':counts['endpoint']+counts['empty'],'empty_leaves':counts['empty'],'verified_endpoint_leaves':counts['endpoint'],'exact_endpoint_policies':counts['policies'],'pivot_capacity_decompositions':2*counts['policies'],'quadratic_coefficient_equalities':91*counts['endpoint'],'positive_density_terms':counts['positive_density'],'open_leaves':len(pending),'whole_cell':not pending,'fresh_leaf_replays':counts['fresh'],'previous_exact_replays_with_identical_leaf_and_ordered_context':counts['reused']}
        if save:result['normalized_source_xz_sha256']=digest(archive)
        output.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n');print(json.dumps(result),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--ref',required=True)
    for k in ('repo','cache','temporary','output'):a.add_argument('--'+k,type=Path,required=True)
    a.add_argument('--archive',type=Path);audit(**vars(a.parse_args()))
