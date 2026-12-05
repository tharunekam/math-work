"""Split the verbatim outer proof at declarations while preserving all 30 arithmetic certificates."""
from argparse import ArgumentParser
import hashlib,json,re
from pathlib import Path
p=ArgumentParser(description=__doc__);p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();s=a.source.read_text();w=a.out.resolve();w.mkdir(exist_ok=True,parents=True)
inside='namespace W40FullCover\n';before,rest=s.split(inside,1)
(w/'RetimedGate.lean').write_text(before+'#print axioms W40Joint.geometric\n')
opens=rest.splitlines()[0]+'\n';logic,tail=rest.split('private theorem joinAll',1);join,tail=tail.split('\n',1);join='private theorem joinAll'+join+'\n'
(w/'RetimedCoverLogic.lean').write_text('import RetimedGate\n'+inside+logic+'end W40FullCover\n#print axioms W40FullCover.fast_sound\n')
pieces,final=tail.split('theorem gAll',1)
starts=list(re.finditer(r'set_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\ndef g(\d+) :',pieces));assert len(starts)==15
mods=[];back=''
for i,m in enumerate(starts):
    assert int(m[1])==i
    text=pieces[m.start():starts[i+1].start() if i<14 else len(pieces)]
    mod=f'RetimedCoverRows{i}';mods.append(mod);back+=text
    (w/(mod+'.lean')).write_text('import RetimedCoverLogic\n'+inside+opens+text+'end W40FullCover\n'+f'#print axioms W40FullCover.g{i}\n#print axioms W40FullCover.f{i}\n')
assert back==pieces
(w/'RetimedCoverVerified.lean').write_text(''.join('import '+m+'\n' for m in mods)+inside+opens+join+'theorem gAll'+final)
print('Verified exact partition of the 15 arithmetic blocks and preserved the original private join helper.')
