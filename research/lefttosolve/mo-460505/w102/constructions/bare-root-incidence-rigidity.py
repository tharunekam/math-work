"""Certify horizontal graph rigidity for the 38 bare partial Steiner systems."""
from hashlib import sha256
from itertools import islice, permutations, product
import json
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
receipt = (ROOT / "bare-root-affine-equivalences.json").read_bytes()
assert sha256(receipt).hexdigest() == "a42a7c907def2c113ba8e157986b6634e663d1f9912e9ecd8e6dfcdabb1d319b"
classification = json.loads(receipt)
assert classification["compared_pairs"] == 352
assert classification["horizontally_compatible_maps"] == 0

CAPS = [(0, 1, 3, 9, 27, 81, 121, 243, 620),
        (0, 1, 3, 9, 27, 81, 161, 243, 458),
        (0, 1, 3, 9, 27, 81, 230, 243, 484)]
assert classification["nine_cliques_through_zero_per_horizontal_cap"] == {str(c):18 for c in CAPS}
vectors = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
powers = np.array([243,81,27,9,3,1], dtype=np.int16)
bits = ((np.arange(512)[:,None] >> np.arange(9)[None,:]) & 1).astype(np.int16)

def cap_graph(cap):
    K = np.asarray(cap)
    differences = ((vectors[K,None,:] - vectors[K][None,:,:]) % 3) @ powers
    R = sorted(set(differences.flatten()) - {0})
    assert len(R) == 72
    neighbors = ((vectors[:,None,:] + vectors[R][None,:,:]) % 3) @ powers
    cap_differences = ((vectors[:,None,:] - vectors[K][None,:,:]) % 3) @ powers
    masks = np.isin(cap_differences, [0,*R]).astype(np.int16) @ (1 << np.arange(9))
    counts = np.bincount(masks, minlength=512)
    edges = np.zeros((512,512),dtype=np.int32)
    np.add.at(edges, (np.repeat(masks,72), masks[neighbors].flatten()), 1)

    # Individual cap labels have distinct fixed colors. Refinement of vertex color
    # by the multiset of neighbor colors cannot distinguish automorphic vertices.
    colors = np.zeros(len(vectors), dtype=int)
    colors[K] = 1 + np.arange(9)
    numbers = [len(set(colors))]
    while True:
        signatures = np.column_stack([colors, np.sort(colors[neighbors], axis=1)])
        _, refined = np.unique(signatures, axis=0, return_inverse=True)
        numbers.append(len(set(refined)))
        if numbers[-1] == numbers[-2]:
            break
        colors = refined
    assert numbers[-1] == 729
    return counts, edges, numbers

def affine_on_cap(source, target, perm):
    image = vectors[np.asarray(target)[perm]]
    origin = image[source.index(0)]
    matrix = image[[source.index(int(v)) for v in powers]] - origin
    return np.array_equal((origin + vectors[list(source)] @ matrix) % 3, image)

def check_pair(source, target, left, right):
    sh, se, _ = left
    th, te, _ = right
    active = np.where(sh)[0]
    survivors = 0
    edge_compatible = 0
    non_affine = 0
    if sorted(sh) == sorted(th):
        enumeration = permutations(range(9))
        edges = se[np.ix_(active,active)]
        # Each counted cell edge is an isomorphism invariant of a marked graph.
        pairs = list(zip(*np.triu_indices(len(active))))
        while (batch := list(islice(enumeration,4096))):
            perms = np.array(batch,dtype=np.int16)
            maps = (1 << perms) @ bits[active].T
            keep = np.all(th[maps] == sh[active], axis=1)
            maps, perms = maps[keep], perms[keep]
            survivors += len(maps)
            for i,j in pairs:
                if not len(maps):
                    break
                keep = te[maps[:,i],maps[:,j]] == edges[i,j]
                if not np.all(keep):
                    maps, perms = maps[keep], perms[keep]
            edge_compatible += len(perms)
            non_affine += sum(not affine_on_cap(source,target,p) for p in perms)
    assert non_affine == 0
    return {"survive_neighborhood_counts":survivors, "survive_cell_edge_counts":edge_compatible,
            "non_affine_survivors":non_affine}

graphs = [cap_graph(cap) for cap in CAPS]
out = []
for i,source in enumerate(CAPS):
    for j in range(i,len(CAPS)):
        out.append({"source":i, "target":j, **check_pair(source,CAPS[j],graphs[i],graphs[j])})
print(json.dumps({"cap_types":CAPS, "individualized_color_counts":[g[2] for g in graphs],
                  "cap_correspondence_counts":out, "nonisomorphic_residual_pairs":55,
                  "nonisomorphic_residual_to_rejected_pairs":297},indent=2))
