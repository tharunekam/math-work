"""Run the exact symmetry solver while gzip-compressing its preorder stream."""
from pathlib import Path
import argparse
import gzip
import os
import shutil
import subprocess
import tempfile
import threading


def main():
    p=argparse.ArgumentParser()
    p.add_argument('solver',type=Path)
    p.add_argument('mask',type=int)
    p.add_argument('prefix',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(dir=a.prefix.parent) as td:
        base=Path(td)/'out'
        fifo=base.with_suffix('.tokens')
        os.mkfifo(fifo)
        def compress():
            with fifo.open('rb') as src, open(a.prefix.with_suffix('.tokens.gz.part'),'wb') as raw:
                with gzip.GzipFile(fileobj=raw,mode='wb',compresslevel=3,mtime=0,filename='') as dst:
                    shutil.copyfileobj(src,dst,1024*1024)
        reader=threading.Thread(target=compress)
        reader.start()
        result=subprocess.run([a.solver.resolve(),str(a.mask),'0',base],stdout=subprocess.PIPE,check=True)
        reader.join()
        # Publish the token/model files only from a complete solver execution.
        a.prefix.with_suffix('.tokens.gz.part').replace(a.prefix.with_suffix('.tokens.gz'))
        base.with_suffix('.models').replace(a.prefix.with_suffix('.models'))
        a.prefix.with_suffix('.stats.json').write_bytes(result.stdout)
        print(result.stdout.decode().strip())

if __name__=='__main__':
    main()
