"""Record reproducible fixed-native inputs and the signed intersection of both remaining donors."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import base64,struct,zlib,hashlib,json,sys
u=SourceFileLoader('u','verify-native-lines.py').load_module()
a=Path('/tmp/w102-jointaudit-1426-ambient');e=Path('/tmp/w102-jointaudit-1426-exact');s=Path('/tmp/w102-shortdomain-dec07/disjunction/host-supply')
def snapshot(path):
    doc=u.read(path)
    return u.raw(doc,'bitmask_zlib_base64','bitmask_sha256')
def archive(data):
    return dict(bytes=len(data),sha256=u.sha(data),zlib_base64=u.pack(data))
def save(path,doc):u.save(path,doc)
def combine(target,prior,p1352,p1426):
    l,r,o=map(snapshot,(p1426,p1352,prior))
    b=snapshot('verified-bare-disjoint.json')
    now=bytes(u|v|(w&x)for u,v,w,x in zip(b,o,l,r))
    keys=[]
    for j,(x,y) in enumerate(zip(o,now)):
        diff=x^y
        while diff:
            bit=diff&-diff;diff^=bit
            k=j*8+bit.bit_length()-1
            if k//2187==min(u.arms(k)):keys.append(k)
    for k in keys:
        for d in u.arms(k):
            x=d*2187+k%2187;assert (now[x//8]>>(x%8))&1 and not(o[x//8]>>(x%8))&1
    assert sum(len(u.arms(k))for k in keys)==u.pop(now)-u.pop(o)
    print(target,u.pop(now),u.sha(now),'additional',len(keys),'shorts',[(k//2187)for k in keys if not k%2187])
    save(target,dict(scope='Specimen 323, conditioned only on D1297=57',source_donor_disjunction='2b605e79a99d9b89da8eb35afcc0b8a8d85c92f6',donors=[1352,1426],baseline=u.sha(o),bare=u.sha(b),source_1352=u.sha(r),source_1426=u.sha(l),additional_normalized_families=keys,signed_cells=u.pop(now),bitmask_sha256=u.sha(now),bitmask_zlib_base64=u.pack(now)))
tables=e/'rows.tsv'
rows=[list(map(int,line.split()))for line in tables.read_bytes().splitlines()]; allowed={tuple(r[:2])for r in rows}
base=u.read('conditional-20526.json')['eligible_ids']; orig={(m,i)for m,x in enumerate(base)for i in x}
removed=u.read(e/'export.json')['removed'];assert orig-allowed=={(m,i) for m,i,_ in removed} and not allowed-orig
bits=bytearray(36*1024)
for m,i in allowed:bits[1024*m+i//8]|=1<<(i%8)
mask=snapshot('p1-native1426-class-exteriors.json'); assert mask==(a/'input.bin').read_bytes()
previous=snapshot(a/'carrier-deficits.json');assert previous==(e/'input.bin').read_bytes()
proposed=377*2187+1351
mark21=[r for r in rows if r[0]==21];assert not any((377,1351) in zip(r[2::2],r[3::2]) for r in mark21)
assert 377 in list(map(int,(e/'marks.tsv').read_text().splitlines()[21].split()))[1:]
t=lambda base:struct.unpack_from('<H',(base/'carriers.u16').read_bytes(),2*proposed)[0]
assert (t(a),t(e))==(1,0)
save('ambient-1426-inputs.json',dict(condition='7#1426 fixed on specimen 323',source_physical_P1='80914c3dd7a91614b37a960665367ba91bc7d147',source_native_20526='addbbdc6ced925be97c12eef5afe03bed171e605',source_exact_filter='de52d4d1569b6d172341b836783edbfc21e6834c',known_sums=(e/'known-119.tsv').read_text(),mandatory_donor_pattern=(e/'compulsory-7-1426.txt').read_text(),marked_native_lines=(e/'marks.tsv').read_text(),native_row_stream=archive(tables.read_bytes()),native_id_bitmap=archive(bits),eligible_20517=len(rows),removed_nine=removed,projective_axes_for_lost_377_sum_1351=sorted(set(u.arms(proposed))|{u.direction(1351)}),required_mark=21,all_current_mark21_rows=len(mark21),carrier_spaces_before_exact_gate=1,carrier_spaces_after_exact_gate=0,procedure='Run enumerate on the source signed P1 mask with known_sums and mandatory_donor_pattern and --joint-hosts. Project zero-carrier deficits. Repeat on the resulting mask with exact-enumerate, additionally passing the marked-native-lines and the complete native row stream.'))
for dirname,target in [(a,'ambient-1426-stock.json'),(e,'ambient-1426-exact.json')]:
    doc=u.read(dirname/'carrier-deficits.json'); doc.pop('unique_geometry_families')
    save(target,doc)
combine('d57-after-ambient-and-326.json','d57-both-complete-single-hulls.json',s/'native-physical/all-34.json','326-independent-replay.json')
