#!/usr/bin/env python3
"""Wait for the shared runtime without changing its lock or any other lane."""
from pathlib import Path
import subprocess, sys, time
for attempt in range(1,6):
    result=subprocess.run([sys.executable,str(Path(__file__).with_name('replay_original_packet.py')),'lean'])
    if result.returncode==0:
        print('Independent clean kernel replay completed on attempt',attempt,flush=True)
        break
    if result.returncode!=75:sys.exit(result.returncode)
    print('Shared runtime busy on attempt',attempt,flush=True)
    if attempt<5:time.sleep(10)
else:sys.exit(75)
