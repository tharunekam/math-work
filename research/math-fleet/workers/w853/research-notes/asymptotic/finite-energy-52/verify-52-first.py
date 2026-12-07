"""Validate all first-pass order-52 receipts and recompute tagged-stream digests."""
import argparse, gzip, hashlib, json, sys, tarfile
from pathlib import Path
from fractions import Fraction

def verify(d):
    def data(k): return json.loads((d/k).read_text())
    def saved(k): return data('saved/'+k+'.json')
    G=1193186062639
    cal=data('cal52.json'); assert cal['orders']==[52,52] and int(cal['normalized'][0][2])==G
    assert data('range.json')['raw']==[478,504,706,886]
    high=data('high-reflected52.json'); assert high['orders']==[52,52] and high['interval']==['.054','.126']
    next_edge=54
    for cap,lo,A,gain,lower in high['rows']:
        assert next_edge==lo and cap>lo and int(lower)>G
        x=Fraction(lo*(256*int(gain)-10**7),2560000000000)
        assert x>0;term=Fraction(1);S=term
        for j in range(1,9):term*=x/j;S+=term
        assert (int(A)*S//1)==int(lower)
        next_edge=cap
    assert next_edge==126 and min(int(r[-1]) for r in high['rows'])==1200238947269
    cap=data('high-capacity-58.json');assert cap['orders']==[52,52] and cap['staticFrom']=='.126'
    rows=[];graphs=[]
    for L in range(2,148,2):
        if L<=36:
            a=saved(f'coarse-{L}');assert len(a)==1 and a[0][:2]==[52,L] and a[0][2]>0
            rows.append([L,'coarse',a[0][2]]);continue
        if L>=84:
            a=saved(f'direct-{L}');assert a['n']==52 and a['L']==L
            v=saved(f'fine-direct-{L}') if L in (96,98) else a['out']
            assert v['N']==52 and v['L']==L and v['upper']==G and v['unit']==10**7 and v['joined']
            x=0;least=10**30
            for lo,hi,value,_,ok in v['cells']:
                assert lo==x and hi>=lo and ok and value*100000>G
                x=hi;least=min(least,value)
            assert x==629776;rows.append([L,'direct',len(v['cells']),least]);continue
        typ='edge' if 56<=L<=66 else 'local'
        a=saved(f'{typ}-{L}');v=a['local'];assert a['n']==v['n']==52 and a['L']==v['L']==L and len(v['audit'])
        if not v['failures']:
            assert 38<=L<=48;rows.append([L,'local',min(x[5] for x in v['audit'])]);continue
        x=min(j['rawMinimum'] for j in v['failures']);unresolved=0
        for c in a['cuts']:
            assert x==c[0] and c[1]>x and c[4]<8000000 and c[5]<8000000
            x=c[1]; unresolved+=not c[6]
        assert x==629776
        if not unresolved: assert L==82;rows.append([L,'thresholds',len(a['cuts'])]);continue
        assert 50<=L<=80
        g=saved(f'fixed-{typ}-{L}');z=g['enumeration']
        assert g['unproved']==0 and g['seen']==int(z[2])==g['counts'][0] and sum(g['counts'][1:])==0
        assert z[0]=='summary' and z[3]=='0' and int(z[5])==unresolved
        sha=hashlib.sha256();count=0
        with gzip.open(d/f'saved/enum-{typ}-{L}.out.gz','rb') as stream:
            for line in stream:
                sha.update(line);count+=1
                assert 0<int(line.rsplit(b' ',1)[1])<1<<unresolved
        assert count==g['seen'] and (not count or 256*52*52*g['positiveLogFloor']>L*10**7)
        graphs.append(dict(L=L,visits=int(z[1]),leaves=count,directions=int(z[4]),cells=unresolved,
                           streamSha256=sha.hexdigest(),logLowerUnits=g['positiveLogFloor'] if count else None))
        rows.append([L,'enumeration',count])
    assert len(rows)==73 and len(graphs)==16 and sum(x['leaves'] for x in graphs)==620918 and sum(x['visits'] for x in graphs)==7982475
    return dict(n=52,naturalUpper=G,coverage=rows,enumerated=graphs,continuous=['.054','.126'],staticFrom='.126')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',nargs='?',default=None);p.add_argument('--save');a=p.parse_args()
    import tempfile
    here=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as temp:
        if a.input: d=Path(a.input)
        else:
            d=Path(temp)
            with tarfile.open(here/'order-52-first-data.tar.gz') as tf:
                for name in tf.getnames():
                    dest=(d/name).resolve();assert dest.is_relative_to(d)
                tf.extractall(d,filter='data')
        result=verify(d)
        if a.save:Path(a.save).write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
        else:
            expected=json.loads((here/'cutoff-52-first.json').read_text());assert result==expected
            print('73 energies; 16 complete streams; 620918 residual profiles; minimum log gain 88012/10000000.')
