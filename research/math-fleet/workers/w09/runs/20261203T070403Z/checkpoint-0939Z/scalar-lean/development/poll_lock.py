"""Observe availability of the read-only dependency cache lock without modifying it."""
import fcntl
from pathlib import Path
from datetime import datetime, timezone
p=Path('/workspace/scratch/993f2fea07fd/lean-env/runtime.lock')
with p.open('rb') as f:
    try:
        fcntl.flock(f,fcntl.LOCK_SH|fcntl.LOCK_NB)
        state='shared access available'
        fcntl.flock(f,fcntl.LOCK_UN)
    except BlockingIOError:
        state='held exclusively'
print(datetime.now(timezone.utc).isoformat(), state)
