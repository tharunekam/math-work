from pathlib import Path
import hashlib
p=Path(__file__).resolve().parent/'multistage'
rows=(p/'checked-primary/strengthened.cnf').read_text().splitlines()[1:]
seen={frozenset(map(int,l.split()[:-1])) for l in rows}
for l in (p/'checked-endpoint/additions.lrat').read_text().splitlines():
    q=list(map(int,l.split()));c=q[1:q.index(0)];key=frozenset(c)
    if key not in seen: seen.add(key);rows.append(' '.join(map(str,c))+' 0')
out=(f'p cnf 278 {len(rows)}\n'+'\n'.join(rows)+'\n').encode()
assert hashlib.sha256(out).hexdigest()=='36c9df77873b8d98fbce588ad0fcd3a121d3d84b4e4817229ba3cea62ba6ea31'
(p/'checked-endpoint/all-symbolic.cnf').write_bytes(out)
