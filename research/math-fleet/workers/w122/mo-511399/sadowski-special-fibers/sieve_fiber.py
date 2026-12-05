"""Apply complete single-unit orbit obstructions to the higher five-input fibers."""
from pathlib import Path
import json,sys
from orbit_sieve import sieve_legs
from verify_orbit_sieve import replay
root=Path(__file__).resolve().parent
def run(tag,j):
    r=json.loads((root/f'fiber-regulator-{tag}.json').read_bytes());z=r['legs'][j][0]
    assert z[0] and z[0]<6500000
    out=sieve_legs(r['abc'],r['classes'][j],z,budget=850)
    if not out['surviving']:assert replay(out)
    (root/f'orbit-fiber-{tag}-{j}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('FIBER',tag,j,out['seeds'],len(out['surviving']),flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
