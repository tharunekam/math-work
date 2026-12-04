"""Check a partial annulus packing and its proposed global fourteen holes."""
import json
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from pathlib import Path


def verify(certificate, original, lifted):
    masks = []
    for path, expected in [(original,'2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662'),
                           (lifted,'af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754')]:
        b = path.read_bytes()
        assert sha256(b).hexdigest() == expected
        masks += [set(map(tuple,m)) for m in json.loads(b)]
    assert len(masks) == 60
    raw = certificate.read_bytes()
    j = json.loads(raw)
    assert j['width'] == 3
    frame = {(r,c) for r,c in product(range(33),repeat=2) if min(r,c,32-r,32-c)<3}
    holes = set(map(tuple,j['holes']))
    assert len(holes)==len(j['holes'])==14 and all(0<=r<33 and 0<=c<33 and 16 not in (r,c) for r,c in holes)
    occ = set()
    for r,c,a,b in j['placements']:
        assert 0<=r<=30 and 0<=c<=30 and a in (0,2) and b in (0,2)
        tile = {(r+a,c+i) for i in range(3)}|{(r+i,c+b) for i in range(3)}
        assert len(tile)==5 and tile&frame and tile.isdisjoint(occ|holes)
        occ.update(tile)
    assert frame <= occ|holes
    qs=[]; hits=[]
    for south,east in product((False,True),repeat=2):
        qs.append(sum((r>16,c>16)==(south,east) for r,c in holes))
        local={(32-r if south else r,32-c if east else c) for r,c in holes}
        hits.append(sum(bool(m&local) for m in masks))
    assert qs==[3,4,4,3] and hits==[60]*4
    def sig(h):
        return [sum((-1)**r for r,c in h if c%3==i) for i in range(3)]
    triples=[sig(holes),sig([(c,r) for r,c in holes])]
    assert all(len(set(t))==1 for t in triples)
    print(json.dumps(dict(certificate_sha256=sha256(raw).hexdigest(),frame_cells=len(frame),
             frame_holes=len(holes&frame),fixed_holes=len(holes),placements=len(j['placements']),
             occupied_cells=len(occ),remaining_potential_tiles=215-len(j['placements']),
             quadrants=qs,masks_by_corner=hits,signed_triples=triples),sort_keys=True))


if __name__=='__main__':
    p=ArgumentParser()
    for key in ('certificate','original_masks','lifted_masks'):
        p.add_argument(key,type=Path)
    a=p.parse_args()
    verify(a.certificate,a.original_masks,a.lifted_masks)
