"""Assemble the exact accepted exponent-pair sources with the repaired density proof."""
from hashlib import sha1,sha256
from pathlib import Path
import json,sys
def digest(data): return sha256(data).hexdigest()
def blob(data): return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def fix_h4(original):
    assert blob(original)=='c038587dfb2023183f867fa3a70f167bbc5c7d5d'
    assert original.count(b'Fleet687.Analysis')==7
    front,marker,tail=original.partition(b'namespace Fleet687.SummedZeros\n')
    assert marker and marker not in tail
    pattern=' rw[eventually_atTop]; refine ⟨max ⌈X⌉₊ 2,λ x hx ↦ ?_⟩'.encode()
    assert tail.count(pattern)==1 and b'Fleet687.Analysis' not in tail
    return front.replace(b'Fleet687.Analysis',b'Analysis')+marker+tail.replace(pattern,pattern.replace(b'rw[eventually_atTop]',b'rw[ShortWindow,eventually_atTop]'))
def assemble(source,out):
    here=Path(__file__).resolve().parent
    manifest=json.loads((here/'manifest.json').read_bytes())
    files={'Reduction':'prime-gap-packet/Reduction.lean','H1':'prime-gap-packet/H1.lean','H2':'prime-gap-versioned/H2.lean','H3':'prime-gap-versioned/H3.lean','H4':'zero-density-shared/H4.lean'}
    out.mkdir(parents=True,exist_ok=True)
    for key,path in files.items():
        raw=(source/path).read_bytes()
        if key=='H4':
            raw=fix_h4(raw)
            assert raw==(here/'H4.lean').read_bytes()
        meta=manifest['sha256_utf8_files'][key]
        assert len(raw)==meta['bytes'] and digest(raw)==meta['sha256'] and blob(raw)==meta['git_blob'],key
        (out/(key+'.lean')).write_bytes(raw)
    (out/'manifest.json').write_bytes((here/'manifest.json').read_bytes())
if __name__=='__main__': assemble(Path(sys.argv[1]),Path(sys.argv[2]))
