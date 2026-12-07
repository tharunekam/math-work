"""Authenticate the two actual price cones and replay all triangle witnesses with exact arithmetic."""
import hashlib
import json
import lzma
import os
from pathlib import Path
import subprocess
import tempfile

from verify_deficient_cover import PINS, read
from verify_pentagon_class_floors import ADJ, SITES

HERE=Path(__file__).resolve().parent
TABLES={
    'palette-2.bin':'95d17e3f8324a5794c1a51201d05b3a01e1b074c0d4f9d5490797d19f6623af9',
    'palette-34.bin':'5256ca56747e04064ae3b47aaa85e785b8c6e1e4af5714cbe6780595c259271c',
    'overrides-2.bin':'c264490333aea579db384da40114da0e96ba23304e3b1c80ea955375cf234177',
    'overrides-34.bin':'5166a9032b1a863bc742fdc6fc89f2d68356abfe65af087b18003755408397ba',
}

def run():
    assert list(ADJ)==[184,240,1376,1345,1283,519,526,2307,668,2400,2076,1664]
    with tempfile.TemporaryDirectory() as tmp:
        staging=Path(tmp)
        binary=staging/'verify_price_triangles'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-UNDEBUG',
                        str(HERE/'verify_price_triangles.cpp'),'-o',str(binary)],check=True)
        for name,expected in TABLES.items():
            raw=lzma.decompress((HERE/(name+'.xz')).read_bytes())
            assert hashlib.sha256(raw).hexdigest()==expected
            (staging/name).write_bytes(raw)
        results=[]
        for flag in (2,34):
            packet=read(f'sharp-joins-{flag}.json',PINS[flag])
            assert packet['flag']==flag and tuple(packet['sites'])==SITES
            rays=packet['extremeRays']
            weights=staging/'primitive-rays.txt'
            weights.write_text(''.join(' '.join(map(str,v))+'\n' for v in rays))
            result=subprocess.run([str(binary),str(weights),str(staging/f'palette-{flag}.bin'),
                                   str(staging/f'overrides-{flag}.bin')],
                                  check=True,capture_output=True,text=True)
            tokens=result.stdout.split()
            assert len(tokens)==10 and tokens[::2]==['generators','palette','direct','split','total']
            counts=dict(zip(tokens[::2],map(int,tokens[1::2])))
            n=len(rays)
            assert counts['generators']==n and counts['total']==n*(n-1)*(n-2)//6
            results.append({'flag':flag,'price_source_sha256':PINS[flag],**counts})
    return {'original_support':22526,'sites':list(SITES),'tables':TABLES,'results':results,
            'certified_triangles':sum(r['total'] for r in results)}

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
