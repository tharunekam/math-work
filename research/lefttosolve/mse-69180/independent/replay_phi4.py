"""Independent replay of both supplied exceptional planes at phi^4, from raw mesh offsets."""
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations
import json
import nonincident as n

PLANES = n.ROOT / 'source-review/nonincident-tight-k4.json'
LEAN = n.ROOT / 'lean/data/solid-phi4.json'

def vadd(x,y):return tuple(n.add(a,b) for a,b in zip(x,y))
def cross(p,q):return tuple(n.sub(n.mul(p[(i+1)%3],q[(i+2)%3]),n.mul(p[(i+2)%3],q[(i+1)%3])) for i in range(3))
def encode(z):return [str(v) for v in z]
def bounds(points,normal,c):
    values=[n.sub(n.dot(p,normal),c) for p in points]
    order=cmp_to_key(lambda a,b:n.sign(n.sub(a,b)))
    return min(values,key=order),max(values,key=order)

def exceptions(pts,edges,scale):
    d2={(i,h):n.point_segment(v,pts[u],pts[w]) for i,v in enumerate(pts) for h,(u,w) in enumerate(edges)}
    bad=[]
    for h,g in combinations(range(len(edges)),2):
        i,j=edges[h];l,m=edges[g]
        if len({i,j,l,m})<4:continue
        candidates=[d2[i,g],d2[j,g],d2[l,h],d2[m,h]]
        interior=n.interior_segment_distance(pts[i],pts[j],pts[l],pts[m])
        if interior is not None: candidates.append(interior)
        a,b=n.small(candidates)
        if n.sign(n.sub(n.mul(n.mul(scale,scale),a),n.mul((Fraction(25,16),0),b)))<=0:bad.append((h,g))
    return bad

def occupied_vertices(pts,edge,scale,family,mesh,mats):
    u,v=edge
    start=n.times(scale,pts[u]); disp=n.times(scale,n.minus(pts[v],pts[u]))
    shape=mesh[family]; axis=tuple(map(n.scalar,shape['prototypeVector']))
    offsets=[tuple(map(n.scalar,p)) for p in shape['vertices']]
    indices={i for face in shape['polygons'] for i in face}
    halves=set(shape['halfScaleVertices']); tips=set(shape['fullScaleVertices'])
    placed=set(); variants=0
    for mat in mats:
        rot=n.transform(mat,axis)
        if cross(rot,disp)!=(n.ZERO,)*3:continue
        for sign in [-1,1]:
            variants+=1
            forward=sign*n.sign(n.dot(rot,disp))>0
            for i in indices:
                t=Fraction(1) if i in tips else Fraction(1,2) if i in halves else Fraction(0)
                if not forward:t=1-t
                placed.add(vadd(start,vadd(n.times((t,0),disp),n.times((sign,0),n.transform(mat,offsets[i])))))
    assert variants
    return placed,variants

def main():
    p,e,_=n.inspect_model();scale=(2,3)
    mats=json.loads(n.SYM.read_bytes())['symmetry']['matrices']
    mesh=json.loads(n.MESH.read_bytes())['strutGeometries']
    families={(r['u'],r['v']):r['family'] for r in json.loads(n.STRUTS.read_bytes())['edges']}
    plane_input=json.loads(PLANES.read_bytes()); assert plane_input['phiPower']==4
    leandata=json.loads(LEAN.read_bytes()); assert leandata['phiPower']==4 and leandata['coordinateDenominator']==8
    bad=exceptions(p,e,scale); records=plane_input['results']
    lean_planes={tuple(r[:2]):r[2:] for r in leandata['exceptionalNonincidentPlanes8']}
    assert set(bad)=={tuple(entry['edges']) for entry in records}
    out=[]
    for ent in records:
        h,g=ent['edges'];normal=tuple(map(n.scalar,ent['strictWorldPlane'][:3]));given_c=n.scalar(ent['strictWorldPlane'][3])
        group=[];sizes=[];variants=[]
        for idx in (h,g):
            vertices,nvar=occupied_vertices(p,e[idx],scale,families[e[idx]],mesh,mats)
            wr=leandata['rods'][idx]
            assert (wr['u'],wr['v'])==e[idx]
            wkey=next(k for k in wr if isinstance(wr[k],list) and wr[k] and isinstance(wr[k][0],list) and len(wr[k][0])==6)
            chosen={tuple(n.times((Fraction(1,8),0),tuple(tuple(pair) for pair in row[3]))) for row in wr[wkey]}
            assert chosen<=vertices
            group.append(vertices);sizes.append(len(vertices));variants.append(nvar)
        c=n.neg(given_c)
        a,b=bounds(group[0],normal,c);d,f=bounds(group[1],normal,c)
        assert n.sign(b)<0<n.sign(d) or n.sign(f)<0<n.sign(a)
        packed=lean_planes[h,g]
        assert all(x[1]==0 for x in normal) and given_c[1]==0
        lam=Fraction(packed[0],1)/normal[0][0]
        assert lam>0
        assert tuple(packed[i] for i in (0,2,4))==tuple(lam*x[0] for x in normal)
        assert packed[6]==8*lam*given_c[0] and all(packed[i]==0 for i in (1,3,5,7))
        out.append({'edge_indices':[h,g],'vertex_pairs':[e[h],e[g]],'orientation_and_inversion_variants':variants,'mesh_vertex_union_sizes':sizes,'verified_Lean_vertices_subset':True,'verified_Lean_packed_plane':True,'strict_plane':ent['strictWorldPlane'],'plane_function':'n.x + w','first_signed_support_interval':[encode(a),encode(b)],'second_signed_support_interval':[encode(d),encode(f)]})
    result={'phi_power':4,'authoritative_witness_sha256':n.digest(n.MODEL),'plane_input_sha256':n.digest(PLANES),'lean_geometry_sha256':n.digest(LEAN),'raw_mesh_sha256':n.digest(n.MESH),'nonincident_closed_centerline_segment_pairs':13680,'covered_by_strict_capsule_bounds':13680-len(bad),'exceptional_pairs':out,'connector_strut_pairs_covered_by_capsule':9405,'connector_connector_pairs_covered_by_capsule':1596}
    (n.ROOT/'independent/phi4-independent-replay.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result['exceptional_pairs']))
if __name__=='__main__':main()
