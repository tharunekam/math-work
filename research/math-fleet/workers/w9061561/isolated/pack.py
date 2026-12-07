"""Archive factor witnesses once and read back every mathematical row losslessly."""
import argparse,gzip,hashlib,json
from pathlib import Path
D=Path(__file__).resolve().parent
def pack(last,directory,archive):
    primes={};records=[]
    for L in range(1,last+1):
        raw=(directory/f'{L:03d}.json').read_bytes();r=json.loads(raw);assert r['length']==L
        fc=r.pop('factor_primality')
        for p,fs in fc.items():
            if p in primes:assert primes[p]==fs
            primes[p]=fs
        records.append(r)
    obj={'format':1,'positive_input_lengths':[1,last],'lucas_primality':primes,'layers':records}
    raw=json.dumps(obj,separators=(',',':'),sort_keys=True).encode()+b'\n'
    with archive.open('wb') as fout:
        with gzip.GzipFile(filename='',mode='wb',compresslevel=9,fileobj=fout,mtime=0)as z:z.write(raw)
    check=json.loads(gzip.decompress(archive.read_bytes()));assert check==obj
    return [len(primes),len(raw),len(archive.read_bytes()),hashlib.sha256(archive.read_bytes()).hexdigest()]
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('last',type=int);ap.add_argument('directory',type=Path);ap.add_argument('archive',type=Path);a=ap.parse_args();print(pack(a.last,a.directory,a.archive))
