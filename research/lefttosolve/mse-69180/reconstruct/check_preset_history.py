"""Independently validate both allowed-size scaffolding and two-point final joins."""
import json
import re
import xml.etree.ElementTree as ET
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

DIR=Path(__file__).resolve().parent

def digest(path): return sha256(path.read_bytes()).hexdigest()
def read(path): return json.loads(path.read_text())
def product(x,y):
    a,b=x;c,d=y
    return a*c+b*d,a*d+b*c+b*d
def vef(s):
    return tuple((int(a),int(b)) for b,a in re.findall(r'\((-?\d+),(-?\d+)\)',s))
def point(s):
    a=list(map(int,s.split()))
    return tuple(zip(a[::2],a[1::2]))
def tsv_edges(path):
    vertices,edges=Counter(),Counter()
    for row in path.read_text().splitlines():
        kind,*value=row.split('\t')
        if kind=='V':vertices[vef(value[0])]+=1
        else:
            assert kind=='E'
            edges[tuple(sorted(map(vef,value)))]+=1
    return vertices,edges

def main():
    preset=DIR/'witness-solid-phi4-preset-join.vZome'
    direct=DIR/'witness-solid-phi4-native.vZome'
    source=DIR.parent/'source-original.vZome'
    direct_tsv=DIR/'solid-phi4-reopened.tsv'
    preset_tsv=DIR/'solid-phi4-preset-reopened.tsv'
    units={o['name']:tuple(map(Fraction,o['unitLength'])) for o in read(DIR.parent/'source-review'/'golden-icosahedral-symmetry.json')['orbits']}
    named={x.get('name') for x in ET.parse(source).getroot().iter('Direction') if x.get('name') and not x.get('name').isdigit()}
    assert len(named)==19
    history=list(ET.parse(preset).getroot().find('EditHistory'))
    edits=Counter(e.tag for e in history)
    assert set(edits)=={'StrutCreation','Hide','DeselectAll','SelectManifestation','JoinPoints'}
    presets=Counter();joins=Counter()
    for i,e in enumerate(history):
        if e.tag=='StrutCreation':
            family=e.get('dir','blue')
            assert family in named
            size=tuple(map(Fraction,e.get('len').split()))
            k=next(n for n,f in ((2,(1,1)),(3,(1,2))) if product(units[family],f)==size)
            presets['phi^'+str(k)]+=1
        elif e.tag=='JoinPoints':
            clear,a,b=history[i-3:i]
            assert clear.tag=='DeselectAll' and a.tag==b.tag=='SelectManifestation'
            joins[tuple(sorted((point(a.attrib['point']),point(b.attrib['point']))))]+=1
    vs,es=tsv_edges(preset_tsv)
    assert (vs,es)==tsv_edges(direct_tsv) and len(vs)==57 and len(es)==171
    assert joins==es and all(c==1 for c in vs.values()) and all(c==1 for c in es.values())
    dposes=read(DIR/'witness-solid-phi4-native-poses.json');pposes=read(DIR/'witness-solid-phi4-preset-poses.json')
    assert dposes['native_sha256']==digest(direct) and pposes['native_sha256']==digest(preset)
    assert dposes['edges']==pposes['edges']
    for j in (dposes,pposes):
        assert j['exact_polygon_cycle_set_matches']==j['exact_vertex_set_matches']=={'struts':171,'balls':57}
        assert j['mesh_mismatches']==[]
    out=dict(preset_native_file=preset.name,preset_native_sha256=digest(preset),direct_native_file=direct.name,direct_native_sha256=digest(direct),
        reopened_geometry_file=preset_tsv.name,reopened_geometry_sha256=digest(preset_tsv),original_2011_two_point_join_command_count=sum(e.tag=='JoinPoints' for e in ET.parse(source).getroot().find('EditHistory')),
        history=dict(edits),scaffold_preset_count=dict(presets),two_point_joins_equal_all_171_final_edges=True,
        exact_visible_graph_identical_to_frozen_direct_model=True,exact_native_render_poses_identical_to_frozen_direct_model=True,
        exact_world_surface_polygon_cycle_sets_identical_to_frozen_direct_model={'balls':57,'struts':171})
    (DIR/'witness-solid-phi4-preset-reopen.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
