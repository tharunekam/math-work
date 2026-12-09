import json
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path
import xml.etree.ElementTree as ET
from analyze import DIR,Z,graph,dif,zero,cross,dot,between,collision,coord
from pool import normal,ray

def generate(input_file,pool_file,outname,scale=1):
    base,edge_list=graph()
    lp=json.loads(pool_file.read_text()); allpoints=tuple(tuple(tuple(c) for c in v) for v in lp)
    vals=input_file.read_text().splitlines()
    assert vals[0]=='0'
    placement=list(map(int,vals[1].split()))[:len(base)]
    assert len(set(placement))==57 and len(edge_list)==171
    vs=tuple(tuple((a*scale,b*scale) for a,b in allpoints[i]) for i in placement)
    axes={ray(normal(s)):family for family,s in (l.split('\t') for l in (DIR/'replay-direction-rays.tsv').read_text().splitlines())}
    counts=Counter(axes[ray(dif(vs[u],vs[v]))] for u,v in edge_list)
    for (u,v),(p,q) in combinations(edge_list,2):
        if {u,v}.isdisjoint((p,q)):
            assert not collision(vs[u],vs[v],vs[p],vs[q])
    for u,v in edge_list:
        delta=dif(vs[v],vs[u]);den=dot(delta,delta)
        for i,x in enumerate(vs):
            t=dif(x,vs[u])
            if i not in (u,v): assert not (zero(cross(delta,t)) and between(dot(delta,t),den))
    iso=json.loads((DIR/'geometry.json').read_text())['brouwer_isomorphism']
    out=dict(scalar_basis=['1','phi'],graph='Brouwer Z/3 x Z/19 form',vertices=[dict(id=i,brouwer=iso[str(i)],point=vs[i]) for i in range(57)],edges=edge_list,named_families=counts,scale=scale)
    (DIR/(outname+'.json')).write_text(json.dumps(out,indent=1)+'\n')
    vef='vZome VEF 6 field golden\n\n57\n'+'\n'.join('(0,0) '+' '.join(f'({b},{a})' for a,b in v) for v in vs)+'\n\n171\n'+'\n'.join(f'{u} {v}' for u,v in edge_list)+'\n\n0\n\n57\n'+' '.join(str(i) for i in range(57))+'\n'
    (DIR/(outname+'.vef')).write_text(vef)
    ET.register_namespace('vzome','http://xml.vzome.com/vZome/4.0.0/')
    model=ET.parse(DIR.parent/'source-original.vZome');h=model.getroot().find('EditHistory');h.clear()
    h.set('editNumber','4');e=ET.SubElement(h,'LoadVEF');e.text=vef
    ET.SubElement(h,'DeselectAll');ET.SubElement(h,'SelectManifestation',{'point':'0 0 0 0 0 0'});ET.SubElement(h,'Hide')
    model.write(DIR/(outname+'.vZome'),encoding='UTF-8',xml_declaration=True)
    print('Exact checks pass',sum(counts.values()),'edges;',dict(counts))
if __name__=='__main__':
    generate(DIR/'extended-best.txt',DIR/'extended-pool-points.json','witness-centerline')
