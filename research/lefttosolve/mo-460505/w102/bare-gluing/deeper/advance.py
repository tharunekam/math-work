"""Advance the eleven unresolved rooted Bose samples and screen actual first-host placements."""
import ctypes
from hashlib import sha256
from itertools import combinations,product
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import time

from verify_wide import source_table,replay,add,sub,neg,rep,line,encode,demand

ORIGINAL='b64214ec2bc8459016e98b38bdd3a4be5cb333ce'
CODE='75d934545ea9344101ee78fe9b7baafe8780030f'
CENSUS='adbecb8a0b26f66aef3a22bf516d52805774e9ac'
WORKER='research/lefttosolve/mo-460505/w102'
OLD=WORKER+'/bare-gluing'
SCOPE=OLD+'/deeper'
PREVIOUS=OLD+'/results/66b9b1af15ae1c94'
WORKFLOW='.github/workflows/w102-deeper-bare.yml'
FILES=[SCOPE+'/'+n for n in ('advance.py','wide.mjs','discover.mjs','verify_wide.py')]+[WORKFLOW]
RESIDUAL=[211,219,248,249,257,291,293,294,296,302,323]
HERE=Path(__file__).resolve().parent


def shell(*command):
    return subprocess.check_output(command)


def archive(commit,path,directory,tmp):
    directory.mkdir()
    bundle=tmp/(directory.name+'.tar')
    shell('git','archive','--output='+str(bundle),commit+':'+path)
    subprocess.run(['tar','-xf',str(bundle),'-C',str(directory)],check=True)


def bare_screen(idx,D,tmp):
    data=tmp/'bare.json';data.write_text(json.dumps({'sample':idx,'defects':sorted(D.items())}))
    try:
        res=subprocess.run(['node','--max-old-space-size=3072',str(HERE/'discover.mjs'),
                            str(HERE/'wide.mjs'),str(data)],capture_output=True,check=True,timeout=110)
    except subprocess.TimeoutExpired:
        return {'status':'UNRESOLVED','reason':'110-second higher-bound search limit'}
    proof=json.loads(res.stdout);demand(proof['sample']==idx,'Wrong sample')
    if 'terminal' in proof:
        return {'status':'EXCLUDED','obstruction':replay(D,proof),'certificate':proof}
    return {'status':'UNRESOLVED','reason':proof['unresolved'],'completed_rounds':proof['rounds'],'metrics':proof['metrics']}


def cut_certificate(D,seed,status):
    def nonlinear():
        a,b,c=seed;t=add(a,add(b,c))
        return len(set(seed))==3 and any(D.get(sub(x,y),t)!=t for x,y in combinations(seed,2))
    demand(nonlinear(),'Reported triangle is not certified noncollinear')
    points=list(seed); seen=set(points); joins=[]
    for j,y in enumerate(points):
        for x in points[:j]:
            key=sub(x,y)
            if key not in D:continue
            z=sub(D[key],add(x,y))
            if z in seen:continue
            joins.append([x,y,z]);points.append(z);seen.add(z)
            if len(points)==28:break
        if len(points)==28:break
    if status==1:
        demand(len(points)==28 and len(joins)==25,'Oversized seed did not replay to 28')
    elif status==2:
        demand(3<len(points)<27 and all(sub(x,y) in D and sub(D[sub(x,y)],add(x,y)) in seen
               for x,y in combinations(points,2)),'Claimed small hull is not fully closed')
    else:
        raise ValueError('Unknown positive obstruction status')
    return {'seed':seed,'joins':joins,'size':len(points),'reason':'oversized' if status==1 else 'closed-small'}


def direct_table(bare,seed,host):
    x,y,z=map(encode,seed)
    t=add(x,add(y,z));h=rep(t);G={h,rep(sub(x,y)),rep(sub(y,z)),rep(sub(x,z))}
    a,v=map(encode,(host['vertex_a'],host['vertex_v']))
    A,V=line(h,a),line(v,a)
    H={a}|G|set().union(*(line(a,p) for p in G));short=H-(A|V|G)
    demand(len(G)==4 and len(H)==13 and len(short)==4,'Invalid vector host geometry')
    D=dict(bare)
    for ds,sign in ((A-{a},neg(a) if host['signs'][0] else a),(V-{v},neg(v) if host['signs'][1] else v),(short,0)):
        for d in ds:
            for key in (d,neg(d)):demand(D.setdefault(key,sign)==sign,'Conflicting host assignment')
    return D


def main():
    demand(not sys.flags.optimize and not os.environ.get('PYTHONOPTIMIZE'),'Assertions disabled')
    demand(os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work' and os.environ['GITHUB_REF']=='refs/heads/research/math-fleet/w102','Unexpected repository/ref')
    trigger=os.environ['GITHUB_SHA']
    demand(shell('git','rev-parse','HEAD').decode().strip()==trigger,'Unexpected trigger')
    with tempfile.TemporaryDirectory(prefix='w102-deeper-') as td:
        tmp=Path(td)
        for commit in [ORIGINAL,CODE,CENSUS]:
            shell('git','fetch','--quiet','--no-tags','--depth=1','origin',commit)
            demand(shell('git','rev-parse','FETCH_HEAD').decode().strip()==commit,'Fetch mismatch')
        src=tmp/'canonical';prev=tmp/'previous'
        archive(ORIGINAL,WORKER+'/constructions',src,tmp);archive(CODE,OLD,prev,tmp)
        sys.path.insert(0,str(prev))
        old=runpy.run_path(str(prev/'search.py'))
        blob=old['rev'];binary=old['binary'];tip=old['latest'];publish=old['append_receipt']
        sources={p:blob(trigger+':'+p) for p in FILES}
        key=sha256(binary(sources)).hexdigest()[:16]
        dest=SCOPE+'/results/'+key
        git=old['git']
        def get(commit,path):
            if not git('ls-tree',commit,'--',path).stdout:return None
            return json.loads(git('show',commit+':'+path).stdout)
        def retired(root,current):
            # A coordination record only affects scheduling; it never establishes a mathematical exclusion.
            data=get(current,SCOPE+'/coordination.json')
            if data is None:return False
            demand(data.get('scope')=='W102 bare first-host continuation' and isinstance(data['pause_roots'],list),
                   'Invalid coordination record')
            return root in data['pause_roots']
        previous=[get(CENSUS,PREVIOUS+f'/sample-{i:03d}.json') for i in old['TARGETS']]
        demand(all(previous) and [v['sample'] for v in previous if v['status']=='UNRESOLVED']==RESIDUAL
               and sum(v['status']=='EXCLUDED' for v in previous)==26,'Previous 37-sample partition differs')
        driver=runpy.run_path(str(src/'screen-one-bose-orbit.py'))
        demand(replay(source_table(src,227),old['CONTROL'])=='closed-nine','Gluing regression failed')
        profile={'initial_minimum_joint_points':5,'allows_four_arbitrary_bridge_points':True,
                 'includes_mixed_known_edge_initial_triples':True,'conditional_trial_cap_per_round':60000,
                 'bridge_lookup_cap_per_round':14000000,'inference_round_cap':8,'glues_per_trial':6}
        common={'source_blobs':sources,'previous_census':CENSUS,'catalogue_commit':ORIGINAL,'trigger_commit':trigger,
                'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'ambient_completion_proved':False}
        active=[];outcomes=[]
        for idx in RESIDUAL:
            current=tip(sources);path=dest+f'/bare-{idx:03d}.json'
            if retired(idx,current):
                outcomes.append([idx,'PAUSED_BY_COORDINATOR']);continue
            D=source_table(src,idx);demand(D==old['via_catalogue'](driver,idx),'Catalogue disagreement')
            row=get(current,path)
            if row is None:
                row={**common,'sample':idx,'hosts':[],'signed_table_sha256':sha256(binary(sorted(D.items()))).hexdigest(),
                     'parameters':profile,**bare_screen(idx,D,tmp)}
                commit=publish(path,row,tmp,sources)
                print('PUBLISHED bare',idx,row['status'],commit,flush=True)
            else:
                demand(row['source_blobs']==sources and row['sample']==idx,'Wrong resumed bare result')
                if row['status']=='EXCLUDED':demand(replay(D,row['certificate'])==row['obstruction'],'Certificate no longer replays')
            outcomes.append([idx,row['status']])
            if row['status']=='UNRESOLVED':active.append(idx)
        snapshot={'source_blobs':sources,'parameters':profile,'results':outcomes,'previous_census':CENSUS,'ambient_completion_proved':False}
        summary_name='/bare-summary.json' if all(status!='PAUSED_BY_COORDINATOR' for _,status in outcomes) else '/bare-partial-'+sha256(binary(outcomes)).hexdigest()[:12]+'.json'
        publish(dest+summary_name,snapshot,tmp,sources)
        checker=tmp/'partial.so'
        subprocess.run(['g++','-O3','-std=c++17','-fPIC','-shared',str(src/'check-partial-hulls.cpp'),'-o',str(checker)],check=True)
        c=ctypes.CDLL(str(checker));Table=ctypes.c_short*2187;Witness=ctypes.c_int*3
        c.check_partial.argtypes=[ctypes.POINTER(ctypes.c_short),ctypes.POINTER(ctypes.c_int)]
        c.check_partial.restype=ctypes.c_int
        deadline=time.monotonic()+40*60
        for idx in active:
            if time.monotonic()>=deadline:break
            current=tip(sources)
            if retired(idx,current):continue
            final=dest+f'/host-{idx:03d}-summary.json'
            if get(current,final) is not None:continue
            D0=source_table(src,idx);base=driver['make_base'](idx);bp=tmp/'base.json';bp.write_bytes(binary(base))
            tools,option=driver['options_after'](bp,[])
            orbit=min(option,key=lambda i:(len(option[i]),i))
            placements=[(v,a,short,signs) for _,short,_,v,a in sorted(option[orbit],key=lambda x:(x[3],x[4]))
                        for signs in product(range(2),repeat=2)]
            pg=tools['PG'];labels=list(map(encode,pg));hole=tools['holes'][orbit]
            order=[[v,a,*s] for v,a,_,s in placements]
            order_hash=sha256(json.dumps(order,separators=(',',':')).encode()).hexdigest()
            checked=0;excluded=0;surviving=[]
            for start in range(0,len(placements),64):
                if time.monotonic()>=deadline:break
                current=tip(sources)
                if retired(idx,current):break
                end=min(start+64,len(placements))
                path=dest+f'/host-{idx:03d}/cases-{start+1:05d}-{end:05d}.json'
                part=get(current,path)
                if part is None:
                    rows=[];certs={}
                    for n in range(start,end):
                        v,a,short,signs=placements[n]
                        host={'orbit':orbit,'vertex_a':list(pg[a]),'vertex_v':list(pg[v]),'signs':list(signs)}
                        D=direct_table(D0,base['long_orbit_seeds'][orbit],host)
                        maskD=dict(D0);va=neg(labels[a]) if signs[0] else labels[a];vv=neg(labels[v]) if signs[1] else labels[v]
                        for mask,value in ((tools['line'](hole,a)&~(1<<a),va),(tools['line'](a,v)&~(1<<v),vv),(short,0)):
                            for p in tools['names'](mask):
                                for d in (labels[p],neg(labels[p])):demand(maskD.setdefault(d,value)==value,'Mask assignment conflict')
                        demand(maskD==D,'Independent signed host tables differ')
                        packed=Table(*([-1]*2187))
                        for d,t in D.items():packed[d]=t
                        witness=Witness();status=c.check_partial(packed,witness)
                        if status:
                            proof=cut_certificate(D,[0,witness[0],witness[1]],status)
                            digest=sha256(binary(proof)).hexdigest();certs[digest]=proof
                            rows.append({'case':n+1,'host':host,'status':'EXCLUDED','certificate':digest})
                        else:rows.append({'case':n+1,'host':host,'status':'UNRESOLVED'})
                    part={**common,'sample':idx,'orbit':orbit,'signed_placements':len(placements),'order_sha256':order_hash,
                          'first_case':start+1,'last_case':end,'filter':'pinned exhaustive single-triangle partial-join cutoff',
                          'checker_source_sha256':sha256((src/'check-partial-hulls.cpp').read_bytes()).hexdigest(),
                          'checker_binary_sha256':sha256(checker.read_bytes()).hexdigest(),'rows':rows,'certificates':certs}
                    commit=publish(path,part,tmp,sources)
                    print('PUBLISHED host interval',idx,start+1,end,commit,flush=True)
                demand(part['sample']==idx and part['order_sha256']==order_hash and part['source_blobs']==sources
                       and [r['case'] for r in part['rows']]==list(range(start+1,end+1)),'Wrong checkpoint interval')
                for row in part['rows']:
                    checked+=1
                    if row['status']=='EXCLUDED':excluded+=1
                    else:surviving.append(row['case'])
            if checked==len(placements):
                summary={'source_blobs':sources,'sample':idx,'orbit':orbit,'order_sha256':order_hash,'checked':checked,
                         'excluded':excluded,'unresolved_one_based':surviving,'all_placements_excluded':not surviving,
                         'ambient_completion_proved':False}
                publish(final,summary,tmp,sources)
                print('EXHAUSTED first-host orbit',idx,orbit,checked,excluded,flush=True)
        print('Bounded continuation finished; persisted intervals are resumed on rerun.',flush=True)


if __name__=='__main__':main()
