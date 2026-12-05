"""Verify the compact 18-point signed-line exclusion in a fresh temporary directory."""
import argparse,base64,hashlib,json,subprocess,tempfile,zlib
from pathlib import Path

def unpack(record):
    result=zlib.decompress(base64.b64decode(record['zlib_base64'],validate=True))
    if hashlib.sha256(result).hexdigest()!=record['sha256']:raise ValueError('Embedded file digest mismatch')
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cxx',default='g++');p.add_argument('--source',type=Path,default=Path(__file__).with_name('independent.cpp'))
    p.add_argument('--baseline-mask',type=Path,help='Optional original five-mask union including the three supplemental cells')
    p.add_argument('--receipt',type=Path,default=Path(__file__).with_name('sparse-premises.json'))
    a=p.parse_args();j=json.loads(a.receipt.read_bytes())
    source=a.source.read_bytes()
    if hashlib.sha256(source).hexdigest()!=j['original_cpp_sha256']:raise ValueError('Unexpected source')
    old=b'||(t&&D[pr[t]]==0)';assert source.count(old)==1
    with tempfile.TemporaryDirectory()as temp:
        d=Path(temp);(d/'pure.cpp').write_bytes(source.replace(old,b''))
        if hashlib.sha256((d/'pure.cpp').read_bytes()).hexdigest()!=j['compiled_cpp_sha256']:raise ValueError('Wrong model')
        data=unpack(j['normalized_points_and_bare_signed_lines'])
        groups=[[int(v)for v in line.split()]for line in data.splitlines()]
        if [r[0]for r in groups]!=[18,597,0,218,0,27]:raise ValueError('Extra restrictions in model')
        for row in groups:
            if row[0]!=len(row)-1:raise ValueError('Malformed input')
        mask=unpack(j['signed_exclusion_submask'])
        if len(mask)!=(2187**2+7)//8 or sum(b.bit_count()for b in mask)!=j['forbidden_cells']:raise ValueError('Wrong sparse mask')
        if a.baseline_mask:
            full=a.baseline_mask.read_bytes()
            if hashlib.sha256(full).hexdigest()!=j['full_exclusion_bitmap_sha256'] or len(full)!=len(mask) or any(a&~b for a,b in zip(mask,full)):
                raise ValueError('Insufficient provenance for extracted cells')
        (d/'bare.txt').write_bytes(data);(d/'mask.bin').write_bytes(mask)
        subprocess.run([a.cxx,'-O3','-std=c++17','-Wall','-Wextra','-pedantic',str(d/'pure.cpp'),'-o',str(d/'audit')],check=True)
        subprocess.run([str(d/'audit'),str(d/'bare.txt'),str(d/'mask.bin'),'350000','0','0',str(d/'rows.tsv')],check=True)
        t=(d/'rows.tsv').read_bytes()
        if t!=unpack(j['complete_2187_root_transcript']):raise ValueError('Exhaustive replay differs')
        rows=[r.split()for r in t.splitlines()]
        if [int(r[0])for r in rows]!=list(range(2187)) or any(r[1]not in(b'STATIC',b'EXCLUDED')for r in rows):raise ValueError('Incomplete proof')
        visits=sum(int(r[2])for r in rows);print(f'{len(rows)} signed roots excluded in {visits} nodes against {j["forbidden_cells"]} signed cells')
if __name__=='__main__':main()
