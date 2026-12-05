from pathlib import Path
import hashlib,json,re
out=Path('result')
audit=(out/'fresh-audit.txt').read_text()
name='EricksonAdjacent.avoid_of_strip'
m=re.fullmatch("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]\s*",audit)
assert m, audit
axioms={w.strip() for w in m.group(1).split(',') if w.strip()}
assert axioms<= {'propext','Classical.choice','Quot.sound'}, axioms
records=[json.loads(ln) for ln in (out/'elaboration.jsonl').read_text().splitlines() if ln.strip()]
assert all(x.get('severity') not in ('warning','error') for x in records)
proof=(out/'Adjacent.lean').read_bytes()
assert hashlib.sha256(proof).hexdigest()==json.loads((out/'input.json').read_bytes())['proof_sha256']
(out/'verdict.json').write_text(json.dumps({'accepted':True,'theorem':name,'scope':'private adjacent-strip theorem check','source_sha256':hashlib.sha256(proof).hexdigest(),'axioms':sorted(axioms),'fresh_type_check':True},indent=2)+'\n')
