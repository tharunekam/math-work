"""Extract 31 additional closed prefix, bound and source-mask checks for the W47 registered file."""
from pathlib import Path
import hashlib,re,sys
p,d=map(Path,sys.argv[1:3]);b=p.read_bytes()
assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='57ec64549092a7f45ca561e0f061eb84990d7d0f'
s=b.decode().splitlines()
out=['import KeyedNumerical','set_option maxRecDepth 100000','set_option maxHeartbeats 160000000',
    'namespace NumericalCoverage','open SierpinskiBitmapRange17']
names=[]
def row(name,prop):
    names.append(name)
    out.extend(['theorem '+name+' : '+prop+' := by decide +kernel','#print axioms '+name])
for l in s:
    if l.startswith('theorem prefix_checked :'):
        row('prefix_checked',l.split(' : ',1)[1].split(' := by')[0])
    if 'have h : ' in l and '.all (fun e => decide (0 < e.1))' in l:
        prop=l.split('have h : ',1)[1].split(' := by')[0]
        row('positive_'+prop.split('.')[0],prop)
row('prefix_product','278460*(prefixMasks.map (fun e => e.1)).prod=prefixMod')
row('tail_product','prefixMod*(restMasks.map (fun e => e.1)).prod=stride')
for l in s:
    if l.startswith('def original : ') or l.startswith('def fullMask ('):
        out.append(l.replace('ℕ','Nat'))
    if 'have receipt : ' in l and '(List.range 9).all' in l:
        row('origin',l.split('have receipt : ',1)[1].split(' := by')[0])
    m=re.search(r'List\.all_eq_true\.mp masks \((\d+),(\d+)\) \(by decide \+kernel\)',l)
    if m:
        row('original_'+m[1],'('+m[1]+','+m[2]+') ∈ original')
assert len(names)==31,names
out.append('end NumericalCoverage')
d.write_text('\n'.join(out)+'\n')
