"""Intersect the actual local Kummer images on the 24+19 global directions."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def lines(name):
    return [json.loads(s) for s in (HERE/name).read_text().splitlines()]


def reduced_basis(vectors):
    pivots={}
    for value in vectors:
        for k in sorted(pivots,reverse=True):
            if value>>(k-1)&1:value^=pivots[k]
        if value:
            k=value.bit_length()
            pivots={j:(v^value if v>>(k-1)&1 else v) for j,v in pivots.items()}
            pivots[k]=value
    return pivots


def residue(value,pivots):
    for k,row in sorted(pivots.items(),reverse=True):
        if value>>(k-1)&1:value^=row
    return value


def kernel(rows,n):
    basis=reduced_basis(rows)
    return [(1<<(i-1))|sum(((v>>(i-1))&1)<<(j-1) for j,v in basis.items())
            for i in range(1,n+1) if i not in basis]


def main():
    ms=lines('basis_masks.txt')[0]
    source=json.loads((HERE.parent/'projected-units/units.json').read_text())
    assert ms==[int(z[0],16) for z in source['kernel_hex_and_projected_characters_22717_25873']]
    ux={(p,j):(d,v) for p,j,d,v in lines('unit_local.jsonl')}
    assert len(ux)==44
    for (p,j),(d,v) in ux.items():
        assert len(v)==19 and all(0<=h<1<<d for h in v)
    locrows=[sum(((w>>i)&1)<<j for j,w in enumerate(val)) for dim,val in ux.values() for i in range(dim)]
    assert len(reduced_basis(locrows))==19
    real=lines('real_rows.jsonl')
    sols=[];allplaces=lines('elliptic_places.jsonl');seen={}
    for tw in (1,2):
        conditions=[];inhabited=set();counts={}
        for curve,p,ki,ids,dims,images,matching in allplaces:
            if curve!=tw:continue
            counts[p]=counts.get(p,0)+1
            assert (p,ki) not in inhabited;inhabited.add((p,ki))
            width=sum(dims);extra=[0]*19;off=0
            assert len(matching)==24
            for j,d in zip(ids,dims,strict=True):
                dim,vals=ux[p,j];assert d==dim
                extra=[u|(v<<off) for u,v in zip(extra,vals)]
                off+=d
            rb=reduced_basis(images);assert len(images)==len(rb)
            columns=[residue(v,rb) for v in matching+extra]
            conditions.extend(sum(((v>>j)&1)<<i for i,v in enumerate(columns)) for j in range(width))
            seen[tw,p,ki]=(ids,dims,matching,extra,rb)
        assert counts=={2:2,3:11,5:2,509:4}
        rr=[mask for i,j,root,mask in real if i==tw]
        assert len(rr)==3 and all(mask<1<<24 for mask in rr)
        conditions.extend(rr)
        base=kernel(conditions,43);mat=kernel([m%(1<<24) for m in conditions],24)
        assert all((v&c).bit_count()%2==0 for v in base for c in conditions)
        cproj={};comps=[]
        for v in base:
            e=v>>24
            while e and e.bit_length() in cproj:e^=cproj[e.bit_length()]
            if e:
                cproj[e.bit_length()]=e
                comps.append([v%(1<<24),v>>24])
        assert len(base)==8==len(comps)+len(mat)
        assert not kernel([c>>24 for c in conditions],19)
        sols.append({'twist':[4,7][tw-1],'matching_basis':mat,'mixed_complement':comps,
                     'global_dimension_tested':43,'strict_localization_rank_on_units':19,
                     'local_condition_rank':len(reduced_basis(conditions)),
                     'survivor_dimension':len(base),'finite_K_places':19,'real_K_places':3})
    rep=json.loads((HERE/'twist7_extra.json').read_text())
    a,e=sols[1]['mixed_complement'][0]
    assert (a,e)==(rep['matching_mask'],rep['projected_unit_mask'])
    fmask=0
    for j,z in enumerate(ms):
        if e>>j&1:fmask^=z
    assert rep['matching_zero_based_indices']==[i for i in range(24) if a>>i&1]
    assert rep['images_zero_based_indices']==[i for i in range(589) if fmask>>i&1]
    for p,ki,ids,dims,values in rep['local_components_p_Kindex_Mindices_bitwidths_bits']:
        ids0,dims0,matching,extra,rb=seen[2,p,ki]
        assert (ids,dims)==(ids0,dims0)
        mask=a|(e<<24);total=0
        for j,z in enumerate(matching+extra):
            if mask>>j&1:total^=z
        assert not residue(total,rb)
        for d,z in zip(dims,values,strict=True):
            assert total%(1<<d)==z
            total>>=d
        assert not total
    return sols


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
