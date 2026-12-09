"""Render the stock-reopened native polyhedron faces at the saved perspective camera."""
import argparse
from fractions import Fraction
from itertools import islice
from math import sqrt
from pathlib import Path
import json
import re
import xml.etree.ElementTree as ET
import numpy as np
from PIL import Image

DIR=Path(__file__).resolve().parent
PHI=(1+sqrt(5))/2

def coeffs(s):
    return tuple((Fraction(a),Fraction(b)) for b,a in re.findall(r'\(([-\d/]+),([-\d/]+)\)',s))
def coords(v):return np.array([float(a)+PHI*float(b) for a,b in v])
def normalize(v):return v/np.linalg.norm(v)

def main():
    args=argparse.ArgumentParser()
    args.add_argument('mesh_tsv',type=Path)
    opt=args.parse_args()
    xml=ET.parse(DIR/'Perkel-57.vZome').getroot()
    colors={d.get('name'):np.fromstring(d.get('color',''),sep=',') for d in xml.iter('Direction') if d.get('color')}
    geometry=json.loads((DIR/'witness-solid-phi4.json').read_text())
    poses=json.loads((DIR/'witness-solid-phi4-preset-poses.json').read_text())
    id_by_point={tuple(tuple(t) for t in v['point']):v['id'] for v in geometry['vertices']}
    family={(row['u'],row['v']):row['family'] for row in poses['edges']}
    view=xml.find('Viewing/ViewModel')
    d=float(view.get('distance'));width=float(view.get('width'))
    look=normalize(np.array([float(view.find('LookDirection').get(axis)) for axis in 'xyz']))
    up=normalize(np.array([float(view.find('UpDirection').get(axis)) for axis in 'xyz']))
    right=np.cross(look,up)
    light=normalize(-look+.65*up-.42*right)
    size=2304
    image=np.full((size,size,3),(247,247,244),dtype=np.uint8)
    depth=np.full((size,size),-np.inf,dtype=np.float32)
    with opt.mesh_tsv.open() as stream:
        for line in stream:
            typ,*locations,count=line.strip().split('\t')
            v=np.array([coords(coeffs(s)) for s in islice(stream,int(count))])
            if typ=='V':
                v+=coords(coeffs(locations[0]));tint=np.array([111.,119.,128.])
            else:
                ids=tuple(sorted(id_by_point[coeffs(s)] for s in locations))
                tint=colors[family[ids]]
            polys=[list(map(int,s.split())) for s in islice(stream,int(next(stream)))]
            z=1/(d+v@look)
            p=np.array([v@right,-v@up]).T*z[:,None]*d*size/width+size/2
            for face in polys:
                for i in range(1,len(face)-1):
                    ix=[face[0],face[i],face[i+1]]
                    tri=p[ix]
                    lo=np.maximum(np.floor(np.min(tri,axis=0)).astype(int),0)
                    hi=np.minimum(np.ceil(np.max(tri,axis=0)).astype(int)+1,size)
                    if np.any(hi<=lo):continue
                    a,b,c=tri
                    den=(b[1]-c[1])*(a[0]-c[0])+(c[0]-b[0])*(a[1]-c[1])
                    if abs(den)<1.e-7:continue
                    x0,y0=lo;x1,y1=hi
                    y,x=np.ogrid[y0:y1,x0:x1];x=x+.5;y=y+.5
                    p0=((b[1]-c[1])*(x-c[0])+(c[0]-b[0])*(y-c[1]))/den
                    p1=((c[1]-a[1])*(x-c[0])+(a[0]-c[0])*(y-c[1]))/den
                    p2=1-p0-p1
                    z0,z1,z2=z[ix];zt=p0*z0+p1*z1+p2*z2
                    olddepth=depth[y0:y1,x0:x1]
                    mask=(p0>=0)&(p1>=0)&(p2>=0)&(zt>olddepth)
                    if not np.any(mask):continue
                    normal=normalize(np.cross(v[ix[1]]-v[ix[0]],v[ix[2]]-v[ix[0]]))
                    if normal@(-look)<0:normal=-normal
                    illumination=.47+.48*max(0,normal@light)+.15*max(0,normal@(-look))
                    col=np.clip(tint*illumination+9,0,255).astype(np.uint8)
                    image[y0:y1,x0:x1][mask]=col;olddepth[mask]=zt[mask]
    Image.fromarray(image).resize((1536,1536),Image.Resampling.LANCZOS).save(DIR/'Perkel-57.png',optimize=True)
if __name__=='__main__':main()
