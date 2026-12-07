import argparse,gzip,hashlib,json,subprocess,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent
def run(args,**kw):return subprocess.run(args,check=True,capture_output=True,**kw)
def main():
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);data=gzip.decompress((R/'E72-H3.txt.gz').read_bytes())
        assert data.count(b'\n')==1454 and hashlib.sha256(data).hexdigest()=='ee5600b9ab7631ccac7d97aeea7af234613c3fc11cde59b3485be72c3522a7a8'
        for name in ('hole-shapes','tight97'):
            run(['c++','-O3','-mpopcnt','-std=c++17',R/(name+'.cpp'),'-o',d/name])
        shapes=run([d/'hole-shapes','10','3'],input=data)
        assert shapes.stdout==(R/'ten72.tsv').read_bytes() and shapes.stderr==(R/'ten72.log').read_bytes()
        lift=run([d/'tight97','10','3'],input=data)
        assert not lift.stdout and lift.stderr==(R/'tight97.log').read_bytes()
        print(json.dumps(dict(roster_sha256=hashlib.sha256(data).hexdigest(),ordinary_parents=1454,shapes=shapes.stdout.decode().splitlines(),lift=lift.stderr.decode().splitlines(),upper_bounds={'11/H3':96,'12/H4':128}),indent=2))
if __name__=='__main__':main()
