"""Escape a keyword without changing its Lean name; retain the original solver tokens and data."""
from pathlib import Path
from hashlib import sha256
import json, re, sys
source, directory = map(Path,sys.argv[1:3])
data = source.read_bytes()
digest = lambda b: sha256(b).hexdigest()
assert digest(data) == '74a5b02e9c0c87069c627459271ee5157aea44b1d7d13d101706569cc4e62002'
lines = data.splitlines(keepends=True)
edits = []
def replace_line(number, old, new):
    before=lines[number-1]
    assert before.count(old)==1,(number,before)
    lines[number-1]=before.replace(old,new)
    edits.append({'source_line':number,'before_sha256':digest(before),'after_sha256':digest(lines[number-1]),
                  'replaced':old.decode(),'replacement':new.decode()})
for number in (780,794,799,833,836):
    replace_line(number, b'omit', '«omit»'.encode())
replace_line(2027,b'{clauses :=',b'{\n    clauses :=')
replace_line(2082,b'{s with value :=',b'{s with\n    value :=')
replace_line(2155,b'{s with clauses :=',b'{s with\n        clauses :=')
repaired=b''.join(lines)
assert re.sub(rb'\s+',b' ',repaired.replace('«omit»'.encode(),b'omit')).replace(b'{ clauses',b'{clauses')==re.sub(rb'\s+',b' ',data)
directory.mkdir(parents=True,exist_ok=True); (directory/'proofs').mkdir(exist_ok=True)
(directory/'proofs'/source.name).write_bytes(repaired)
manifest={'source_sha256':digest(repaired),'bytes':len(repaired),'registered_parent':data.splitlines()[0].decode(),'core_clauses':9538,'unreduced_clauses':26849,'decision_count':138465,'huffman_bits':1241817,'max_code_length':17,'cases':990,'traces_sha256':'9871244b51f2cceff37d008e9a983de43dd2a3168ee1436f62c9e7c1da0165a8','stock_native':'pending'}
(directory/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
norm=lambda s:re.sub(rb'\s+',b'',s.replace('«omit»'.encode(),b'omit'))
assert norm(data)==norm(repaired)
# Numeric literal stream covers every bit of the mask, symbol table, decision arrays and all natural constants.
nums=lambda s:re.findall(rb'(?<![A-Za-z0-9_])(?:0[xX][0-9A-Fa-f]+|[0-9]+)(?![A-Za-z0-9_])',s)
n=nums(data); assert n==nums(repaired)
(directory/'syntax-delta.json').write_text(json.dumps({'original_sha256':digest(data),'new_sha256':digest(repaired),
   'original_git_blob':'192c3479c28d7aaabc25311a016724bc8f3d88a9','new_git_blob':__import__('hashlib').sha1(b'blob '+str(len(repaired)).encode()+b'\0'+repaired).hexdigest(),
   'edits':edits,'normalized_bytes_sha256':digest(norm(data)), 'numeric_literals':len(n),
   'numeric_literal_stream_sha256':digest(b'\0'.join(n))},indent=2)+'\n')
