"""Resume flushed native cases after an OS kill, stopping on any other failure."""
import argparse
from pathlib import Path
import signal
import subprocess
import sys
import time

def measure(path):
    return sum(len(f.read_bytes().splitlines()) for f in path.glob('mark-*.tsv'))
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('geometry',type=Path);p.add_argument('bank',type=Path);p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('chain',type=Path);a=p.parse_args()
    script=a.geometry/'host-supply/continue-mapped-native.py'
    unchanged=0
    while unchanged<3:
        before=measure(a.out)
        run=subprocess.run([sys.executable,script,a.geometry,a.bank,a.input,a.out,'--mapped-next',a.chain],stderr=subprocess.PIPE)
        if run.returncode==0:return
        diagnostic=run.stderr.decode(errors='replace');print(diagnostic, file=sys.stderr,flush=True)
        if run.returncode!=-signal.SIGKILL and ("'saved'," not in diagnostic or ', -9)' not in diagnostic):
            raise SystemExit(run.returncode)
        after=measure(a.out);unchanged=0 if after>before else unchanged+1
        print('Stopped by OS. Verified flushed records:',after,'unchanged retries:',unchanged,flush=True)
        if unchanged<3:time.sleep(2 if after>before else 8)
    raise SystemExit('No new case after three recoveries')
if __name__=='__main__':main()
