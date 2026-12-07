import base64,hashlib,json,lzma,os,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def main():
    X=json.loads((ROOT/'fifteen-arrays.json').read_text())[0][2]
    classes=json.loads((ROOT/'four-max-orbits.json').read_text())
    files=json.loads((ROOT/'double-host-arrays.json').read_text())
    payload=lzma.decompress(base64.b64decode((ROOT/'double-host-arrays.xz.b64').read_bytes()))
    with tempfile.TemporaryDirectory()as work:
        os.chdir(work)
        with open('input','w')as out:
            for i,(H,_) in enumerate(classes):print(i,*X,*H,file=out)
        for src in ['double-host-layouts','fill-known-planes']:
            subprocess.run(['c++','-O2','-std=c++17',str(ROOT/(src+'.cpp')),'-o',src],check=True)
        logs=[subprocess.run(['./double-host-layouts','input','layouts'],check=True,capture_output=True).stdout,
              subprocess.run(['./fill-known-planes','input','layouts','filled'],check=True,capture_output=True).stdout]
        for actual,name in zip(logs,['double-host.log','marked-double-hosts.log']):
            assert actual==(ROOT/name).read_bytes()
        at=0
        for name,meta in zip(['layouts','filled'],files):
            data=Path(name).read_bytes();assert len(data)==meta['bytes']
            assert hashlib.sha256(data).hexdigest()==meta['sha256']
            assert payload[at:at+len(data)]==data;at+=len(data)
        assert len(payload)==at
        print('PASS 99 types → 19,232 layouts → 4,458 physical marked boards in 8 maximum orbits.')
if __name__=='__main__':main()
