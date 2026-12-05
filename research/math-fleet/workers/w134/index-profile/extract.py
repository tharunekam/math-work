"""Export 16 reproducible, nonoverlapping slices of the real H2-47 trace."""
from pathlib import Path
from hashlib import sha256
import base64, gzip, json, sys
root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))
from emit_signotope import read_proof

if __name__ == '__main__':
    path = Path(__file__).parent
    tr = root/'w134-h2/probing/core/best-47-247375.lrat.gz'
    cnf = root/'w134-h2/cert/H2.cnf'
    vs, rows, hints, initial = read_proof(cnf, tr)
    m = 128
    starts = [j * (len(rows)-m) // 15 for j in range(16)]
    order = [0, 15, 1, 14, 2, 13, 3, 12, 4, 11, 5, 10, 6, 9, 7, 8]
    starts = [starts[j] for j in order]
    sample = [row for start in starts for row in rows[start:start+m]]
    data = {'cnf_sha256':sha256(cnf.read_bytes()).hexdigest(),
            'lrat_gz_sha256':sha256(tr.read_bytes()).hexdigest(),
            'variables':len(vs), 'digits':max(map(len, rows)).bit_length(),
            'all_rows':len(rows),'all_initial':initial,
            'slice_starts':starts,'slice_length':m,'rows':sample}
    raw = json.dumps(data, separators=(',', ':')).encode()
    encoded = base64.b85encode(gzip.compress(raw, mtime=0)).decode()
    for j, pos in enumerate(range(0, len(encoded), 8000)):
        (path/f'sample-{j:02}.b85').write_text(encoded[pos:pos+8000]+'\n')
    print(len(sample),len(raw),len(encoded),sha256(raw).hexdigest())
