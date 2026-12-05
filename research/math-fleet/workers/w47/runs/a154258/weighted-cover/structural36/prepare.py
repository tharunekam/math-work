"""Regenerate the full-AP 36-slot matrices from published independent inputs."""
import argparse
import hashlib
import io
import json
import tarfile
from pathlib import Path

TRACK=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def five_point_classes(raw):
    lines=iter(raw.decode().splitlines())
    count,free,nrows=map(int,next(lines).split())
    assert free==2
    rows=[]
    for _ in range(nrows):
        p,classes=map(int,next(lines).split())
        groups=[next(lines) for _ in range(classes)]
        groups=[g for g in groups if int(g.split(' ',1)[0])>4]
        if groups:
            rows.append((p,groups))
    assert list(lines)==[]
    return count,rows

def matrix(count,rows):
    result=[f'{count} 4 {len(rows)}']
    for p,groups in rows:
        result.append(f'{p} {len(groups)}')
        result.extend(groups)
    return ('\n'.join(result)+'\n').encode()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('previous_archive',type=Path)
    ap.add_argument('three_hit_dir',type=Path)
    ap.add_argument('output',type=Path)
    ns=ap.parse_args()
    prev=ns.previous_archive.read_bytes()
    assert digest(prev)=='0e8b770a2aedb64c3ef8cc9302ad7ee4168edb1881e3637bc6653f0990c44a06'
    with tarfile.open(fileobj=io.BytesIO(prev),mode='r:gz') as archive:
        old=json.load(archive.extractfile('data/periods-and-filters.json'))
    caps={**old['qcap'],'19':[45],'23':[64]}
    periods={}
    profiles=[]
    for p in sorted(old['periods'],key=int):
        row=old['periods'][p]
        reasons=[]
        if row['cost']>36:reasons.append('normalized weight exceeds 36')
        for q in sorted(row['factors'],key=int):
            e=row['factors'][q];qnum=int(q)
            if qnum<5:continue
            cap=(4*qnum+8)//3
            threshold=caps[q][min(e,len(caps[q]))-1] if q in caps else ((qnum*qnum+cap-1)//cap if qnum>=7 else (qnum+1)//2)
            if threshold>36:reasons.append(f'top layer {q} needs {threshold}')
        periods[p]={**row,'excluded':reasons}
        if reasons:continue
        assert set(map(int,row['factors'])).issubset(TRACK)
        profiles.append(' '.join(map(str,[p,*[row['factors'].get(str(q),0) for q in TRACK]])))
    ns.output.mkdir(exist_ok=True,parents=True)
    profile=('\n'.join(profiles)+'\n').encode()
    assert hashlib.sha1(b'blob '+str(len(profile)).encode()+b'\0'+profile).hexdigest()=='0880852e44e54bd401fe8718df076d745e3709f5'
    (ns.output/'period-profiles.txt').write_bytes(profile)
    checks=[]
    for side,suffix in enumerate(('even','odd')):
        raw=(ns.three_hit_dir/f'three-hit-{suffix}.txt').read_bytes()
        n,rows=five_point_classes(raw)
        original=matrix(n,rows)
        expected=old['matrices'][side]
        assert digest(original)==expected['input_sha256']
        filtered=[(p,g) for p,g in rows if not periods[str(p)]['excluded']]
        result=matrix(n,filtered)
        expected_output=['9cfd1bf8fbe58bac8d0b73e94dfea77049519cbc7f13ce0fe06a32e16d620c6c','765eef34c7735e672f52e9cedfb3a54b8d04ac086b103cdbe3542fcb26ec9cfa'][side]
        assert digest(result)==expected_output
        name=f'ninewide-{side}.txt'
        (ns.output/name).write_bytes(result)
        checks.append(dict(input=name,input_sha256=digest(original),input_primes=len(rows),remaining=len(filtered),output_sha256=digest(result)))
    (ns.output/'periods-and-filters.json').write_text(json.dumps(dict(qcap=caps,matrices=checks,periods=periods),indent=2)+'\n')
    print(json.dumps(checks))

if __name__=='__main__':
    main()
