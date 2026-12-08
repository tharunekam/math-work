"""Collect and validate fixed-angle receipts for both four-chord families."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
import json,sys

def summary(files,expected,source):
    assert expected=={int(p.name.split('-')[1].split('.')[0]) for p in files}
    rows=[];individual=[]
    for path in sorted(files):
        raw=path.read_bytes();data=json.loads(raw)
        if 'support_sha256' in data:
            src=source/(path.name.replace('-grades','-support'))
            assert sha256(src.read_bytes()).hexdigest()==data['support_sha256']
            assert [a['phase'] for a in data['results']]==[a['phase'] for a in json.loads(src.read_bytes())['phases']]
        else:
            assert data['input_sha256']==[sha256((source/f"ap-{data['seed']}{suffix}.json").read_bytes()).hexdigest() for suffix in ('','-generic')]
            assert data['factors']==len(data['results'])
        assert all(not a.get('pending') and a['roots']==a['degenerate']+len(a['grades']) for a in data['results'])
        individual.append([data['seed'],len(data['results']),sha256(raw).hexdigest()])
        rows+=data['results']
    grades=[g for r in rows for g in r['grades']]
    hist=Counter()
    for g in grades:
        if 'rich_upper' in g:assert g['rich_upper']<g['required']==3
        else:
            for n,h,count in g['large']:
                assert n>=17 and h>=2 and count>=1
                hist[n,h]+=count
    return dict(classes=len(files),class_field_bindings=len(rows),
                distinct_real_field_polynomials=len({tuple(r['phase']) for r in rows}),
                roots=sum(r['roots'] for r in rows),degenerate=sum(r['degenerate'] for r in rows),
                excluded_by_companion_bound=sum('rich_upper'in g for g in grades),
                full_seed_board_grades=sum('maximum'in g for g in grades),
                largest_full_board=max(g['maximum'] for g in grades if 'maximum'in g),
                large_by_order_and_rare_classes=[[n,h,c] for (n,h),c in sorted(hist.items())],files=individual)
if __name__=='__main__':
    r=Path(sys.argv[1]);expected=json.loads(Path(sys.argv[2]).read_text())
    a=summary(list((r/'rich-graded').glob('ap-*.json')),set(expected['ap']),r/'rich-input')
    t=summary(list((r/'triangle-seven').glob('triangle-*-grades.json')),set(expected['triangle']),r/'triangle-seven')
    print(json.dumps({'ap':a,'triangle':t},separators=(',',':')))
