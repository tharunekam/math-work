"""Check all decoded stages against the earlier proof schedule using ordinary Lean kernel reduction."""
import argparse,hashlib,json,lzma
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
raw=lzma.decompress(a.source.read_bytes());assert hashlib.sha256(raw).hexdigest()=='8ea7ca298f996e48cb1c84d481547e84be3ee3d7a97135f6108dd137388909db'
flat=[r for wave in json.loads(raw)[0] for r in wave];ranks={r:i for i,r in enumerate(sorted(set(flat)))};assert len(flat)==52664
lines=['import Rice','namespace W40PeerTapeChecked']
for start in range(0,len(flat),240):
    i=start//240;rows=','.join(str(ranks[j]) for j in flat[start:start+240])
    lines.extend(['set_option maxRecDepth 32768 in','set_option maxHeartbeats 10000000 in',f'theorem stage{i} : W40RiceTape.span {i} 1 = [{rows}] := by decide +kernel'])
lines+=['end W40PeerTapeChecked','#print axioms W40PeerTapeChecked.stage219'];a.out.write_text('\n'.join(lines)+'\n')
