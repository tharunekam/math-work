from pathlib import Path
import hashlib,json,time,subprocess,sys
d=Path(__file__).resolve().parent
target=d/'WordRankWindow.lean'
expected=hashlib.sha256(target.read_bytes()).hexdigest()
receipt=d/'WordRankWindow.receipt.json'
while True:
    if receipt.is_file():
        try:
            current=json.loads(receipt.read_text())
        except (OSError,ValueError):
            current={}
        if current.get('source_sha256')==expected:
            if current['exit'] or 'sorryAx' in current['stdout']:
                print('The current rank-window proof must be corrected before this join.',flush=True)
                sys.exit(1)
            break
    time.sleep(10)
print('Verified exact rank-window prerequisite',expected,flush=True)
subprocess.run([sys.executable,str(d/'core_verify.py'),'WordCountComplete'],check=True)
