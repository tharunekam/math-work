"""Exhaustively check Allowed, choicesFor, unitsAt, and unitsOf from the frozen proof."""
import hashlib,json,re,sys
from pathlib import Path

raw=Path(sys.argv[1]).read_bytes()
digest=hashlib.sha256(raw).hexdigest()
assert digest == '53e0f187ea17db7a6b65ea38e2ed19b54c9a15e13215ab4a6908ee603530a703'
lines=raw.decode().splitlines()
requirements = []
for i,line in enumerate(lines[2294:2319],2295):
    atoms=re.findall(r'b\.b(\d+) = (true|false)',line)
    assert atoms
    neg='¬' in line
    requirements.append((neg,[(int(pos),val=='true') for pos,val in atoms]))
words=[int(x) for x in lines[2327].split('#[',1)[1].rstrip(']').split(',')]
assert len(words)==len(set(words))==990
bits=[(int(i),int(scale)) for i,scale in re.findall(r'if b\.b(\d+) then (\d+) else 0',lines[2325])]
assert bits==[(i,2**i) for i in range(14)]
choices=[tuple(map(int,item)) for item in re.findall(r'if w\.testBit (\d+) then (\d+) else (\d+)',' '.join(lines[2331:2347]))]
pairs=[tuple(map(int,item)) for item in re.findall(r'\((\d+),b\.b(\d+)\)',lines[2349])]
assert len(choices)==len(pairs)==14
indices={word:i for i,word in enumerate(words)}
ok=0
for word in range(2**14):
    bits=[bool(word>>i&1) for i in range(14)]
    allowed=all((not all(bits[i]==v for i,v in clause)) if neg else all(bits[i]==v for i,v in clause) for neg,clause in requirements)
    assert allowed==(word in indices)
    if allowed:
        i=indices[word];assert i<990
        units=[yes if words[i]>>bit&1 else no for bit,yes,no in choices]
        assert units==[2*identifier+(not bits[pos]) for identifier,pos in pairs]
        ok+=1
result={'kind':'independent integer enumeration of classify; no kernel verdict','source_sha256':digest,'domain':2**14,'allowed':ok,'candidate_validWords':len(words),'all_indices_bounded':True,'unit_equalities':14*ok,'source_lines':[[2200,2200],[2294,2323],[2325,2353],[2355,2363]]}
Path(sys.argv[2]).write_text(json.dumps(result,indent=2)+'\n');print(result)
