"""Individually replay and strengthen each signed compulsory host that passed the exact initial screen."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def canonical(doc):
    return json.dumps(doc,sort_keys=True,separators=(',',':')).encode()


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('geometry','canonical','forced-hosts','primary-bank','additional-bank','output'):
        parser.add_argument('--'+key,type=Path,required=True)
    args=parser.parse_args()
    sys.path.insert(0,str(args.geometry.resolve()))
    import verify_wide as V
    bare=V.source_table(args.canonical,323)
    doc=json.loads(args.forced_hosts.read_bytes())
    parent=sha256(args.forced_hosts.read_bytes()).hexdigest()
    require(doc['sample']==323 and doc['direction']==1446,'Wrong parent domain')
    bank={}
    for file in (args.primary_bank,args.additional_bank):
        for h,row in json.loads(file.read_bytes())['proof_bank'].items():
            proof=row['certificate']
            require(sha256(canonical(proof)).hexdigest()==h,'Mismatching certificate digest')
            bank[h]=proof
    args.output.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        table_file=Path(tmp)/'physical.json'
        for t,val in sorted((int(t),v)for t,v in doc['cases'].items()):
            selected=[r for r in val['signed_placements']if r['status']=='survived']
            if not selected:
                continue
            path=args.output/f'sum-{t:04}.json'
            if path.exists():
                saved=json.loads(path.read_bytes())
                require(saved['parent_sha256']==parent and len(saved['results'])==len(selected),'Incompatible prior checkpoint')
                continue
            rows=[];evidence={}
            for row in selected:
                D=dict(bare)
                arms=set(val['new_support'])-{V.rep(t)}
                for group,s in ((arms,t),(row['arms'],row['sum']),(row['short'],0)):
                    for u in group:
                        for d in [u,V.neg(u)]:
                            require(D.setdefault(d,s)==s,'Signed table conflicts')
                require(all(d in D for d in val['forced_vector_host']),'Host assignment incomplete')
                rec={'arms':row['arms'],'signed_sum':row['sum'],'table_sha256':sha256(canonical(sorted(D.items()))).hexdigest()}
                for h,proof in bank.items():
                    try:
                        kind=V.replay(D,proof)
                    except ValueError:
                        continue
                    rec.update(status='EXCLUDED',kind=kind,proof_sha256=h,method='physical transfer')
                    evidence[h]=proof
                    break
                else:
                    table_file.write_bytes(canonical({'sample':323,'defects':sorted(D.items())}))
                    try:
                        out=subprocess.run(['node','--max-old-space-size=150',str(args.geometry.resolve()/'discover.mjs'),
                                            str(args.geometry.resolve()/'wide.mjs'),str(table_file)],check=True,capture_output=True,timeout=25)
                    except subprocess.TimeoutExpired:
                        rec.update(status='UNRESOLVED',reason='25-second search bound')
                    except subprocess.CalledProcessError as failure:
                        if failure.returncode not in (-9,-6,134,137):
                            raise
                        rec.update(status='UNRESOLVED',reason='memory bound')
                    else:
                        result=json.loads(out.stdout)
                        if 'terminal' in result:
                            kind=V.replay(D,result);h=sha256(canonical(result)).hexdigest()
                            rec.update(status='EXCLUDED',kind=kind,proof_sha256=h,method='conditional geometric discovery')
                            evidence[h]=result
                        else:
                            require('unresolved' in result and 'metrics' in result,'Invalid search result')
                            rec.update(status='UNRESOLVED',reason=result['unresolved'],metrics=result['metrics'])
                rows.append(rec)
            total=Counter(r['status']for r in rows)
            material={'sample':323,'direction':1446,'sum':t,'parent_sha256':parent,'stronger_outcomes':dict(total),
                      'all_signed_hosts_excluded':not total['UNRESOLVED'],'results':rows,'proofs':evidence,'ambient_completion_proved':False}
            path.with_suffix('.tmp').write_bytes(canonical(material)+b'\n')
            path.with_suffix('.tmp').replace(path)
            print('signed sum',t,'global physical outcomes',dict(total),flush=True)


if __name__=='__main__':
    main()
