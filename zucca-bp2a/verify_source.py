#!/usr/bin/env python3
"""Replay the BP2a source reconstruction, not a tiling proof."""
import argparse
from collections import deque
import hashlib
import json
from pathlib import Path

DATA_SHA256 = '3a11da01b0c4007da615b8ff047bd3b45292eb03e83df2c0f83302a029cc6d4b'
A_EDGES = {'N': [(0,1),(1,1)], 'W': [(0,0),(0,1)], 'S0': [(0,0),(1,0)], 'S1': [(1,0),(2,0)]}
B_LEGS = {'N': [(0,1),(1,1)], 'E': [(1,1),(1,0)]}
I = [[1,0],[0,1]]
R = ([[0,-1],[1,0]], [1,0])
F = ([[-1,0],[0,1]], [1,0])

def require(ok, message):
    if not ok:
        raise ValueError(message)
def mask(s):
    require(len(s)==144, 'expected 24 rows of 24 bits')
    return tuple(tuple(int(c) for c in f'{int(s[i:i+6],16):024b}') for i in range(0,144,6))
def rot(a):
    return tuple(tuple(r) for r in zip(*a))[::-1]
def flip(a):
    return tuple(r[::-1] for r in a)
def mismatch(a,b):
    return sum(x!=y for ar,br in zip(a,b) for x,y in zip(ar,br))
def matmul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def transform(m,v,p):
    return tuple(sum(m[i][j]*p[j] for j in range(2))+v[i] for i in range(2))
def compose(outer,inner):
    m,v=outer; n,w=inner
    return matmul(m,n),list(transform(m,v,w))
def flood(a,start):
    require(a[start[0]][start[1]], 'base yellow seed missing')
    seen={start}; q=deque([start])
    while q:
        y,x=q.popleft()
        for yy,xx in ((y-1,x),(y+1,x),(y,x-1),(y,x+1)):
            if 0<=yy<24 and 0<=xx<24 and a[yy][xx] and (yy,xx) not in seen:
                seen.add((yy,xx)); q.append((yy,xx))
    return tuple(tuple(int((y,x) in seen) for x in range(24)) for y in range(24))

def check(d,image=None):
    masks=[mask(s) for s in d['B_masks_hex']]; ref=masks[0]
    require(len(set(masks))==8,'expected all eight distinct source masks')
    base=mask(d['base_yellow_mask_hex']); base_B=flood(base,(1,22))
    require(all(not v or a==b for ar,br,vr in zip(rot(ref),base_B,base) for a,b,v in zip(ar,br,vr)), 'base orientation mismatch')
    palette=((0,0,0),(255,255,0),(255,255,255))
    ar=d['A_interior_rgb_rows']; require(len(ar)==22 and all(len(s)==22 for s in ar),'A interior size mismatch')
    a_bytes=bytes(v for s in ar for c in s for v in palette[int(c)])
    require(hashlib.sha256(a_bytes).hexdigest()==d['A_interior_rgb_sha256'],'A interior hash mismatch')
    if image is not None:
        from PIL import Image
        im=Image.open(image).convert('RGB')
        require(list(im.size)==d['dimensions'],'source dimensions mismatch')
        require(hashlib.sha256(im.tobytes()).hexdigest()==d['input_rgb_sha256'],'source RGB hash mismatch')
        require(tuple(tuple(int(p==(255,255,0)) for p in [im.getpixel((54+x,26+y)) for x in range(24)]) for y in range(24))==base,'base crop mismatch')
    combos=set(); labels=set(); output=[]
    for label,(ax,ay),(bx,by),edge,leg,cell,unit_map,m,v,det,idx in d['pieces']:
        require(label not in labels,'duplicate label'); labels.add(label)
        actual=masks[idx]
        if image is not None:
            got=tuple(tuple(int(im.getpixel((bx+x,by+y))!=(255,255,255)) for x in range(24)) for y in range(24))
            require(got==actual,label+': B source crop mismatch')
            require(im.crop((ax+1,ay+1,ax+23,ay+23)).tobytes()==bytes([255,255,0])*484,label+': A full square mismatch')
            require(im.crop((ax+24,ay+1,ax+46,ay+23)).tobytes()==a_bytes,label+': A cut region mismatch')
        scores=[]
        for reflected in (False,True):
            cand=flip(ref) if reflected else ref
            for r in range(4):
                scores.append((mismatch(actual,cand),reflected,r)); cand=rot(cand)
        scores.sort(); err,reflected,r=scores[0]
        require(err==0 and scores[1][0]==72,label+': raster uniqueness mismatch')
        exponent=(r+1 if reflected else r-1)%4
        require(unit_map=='R^'+str(exponent)+(' F' if reflected else ''),label+': unit map mismatch')
        affine=F if reflected else (I,[0,0])
        for _ in range(exponent): affine=compose(R,affine)
        mm,vv=affine; vv=[vv[i]+cell[i] for i in range(2)]
        require((mm,vv)==(m,v),label+': affine mismatch')
        require(matmul([[m[j][i] for j in range(2)] for i in range(2)],m)==I,label+': not orthogonal')
        require(m[0][0]*m[1][1]-m[0][1]*m[1][0]==det==(-1 if reflected else 1),label+': wrong determinant')
        hits=[k for k,ends in B_LEGS.items() if {transform(m,v,p) for p in ends}==set(A_EDGES[edge])]
        require(hits==[leg],label+': wrong glue endpoints')
        combos.add((edge,leg,reflected))
        output.append(dict(label=label,A_origin_in_source_pixels=[ax,ay],B_cell_origin_in_source_pixels=[bx,by],A_glue_segment=edge,B_glue_leg=leg,B_cell_translation=cell,B_unit_cell_map=unit_map,B_affine_matrix=m,B_affine_translation=v,B_reflected_relative_to_original=reflected,determinant=det,transformed_B_glue_endpoints=[list(transform(m,v,p)) for p in B_LEGS[leg]],A_glue_endpoints=[list(p) for p in A_EDGES[edge]],raster_mismatches=err,next_best_raster_mismatches=scores[1][0]))
    require(labels=={f'R{r}C{c}' for r in (1,2) for c in range(1,9)},'wrong labels')
    require(combos=={(e,l,f) for e in A_EDGES for l in B_LEGS for f in (False,True)} and len(output)==16,'wrong inventory')
    return output

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path,default=Path(__file__).with_name('source_data.json'))
    p.add_argument('--source-image',type=Path,help='optional original GIF or PNG (requires Pillow)')
    p.add_argument('--output',type=Path,help='optional expanded mapping JSON')
    a=p.parse_args(); raw=a.data.read_bytes()
    require(hashlib.sha256(raw).hexdigest()==DATA_SHA256,'compact data SHA-256 mismatch')
    d=json.loads(raw); rows=check(d,a.source_image)
    if a.output: a.output.write_text(json.dumps({'scope':'source reconstruction only','A_glue_segments':A_EDGES,'B_glue_legs':B_LEGS,'pieces':rows},indent=2)+'\n')
    print(json.dumps({'status':'PASS','pieces':len(rows),'unique_matches':16,'next_best_difference':72,'original_image_checked':a.source_image is not None,'scope':'source reconstruction only, no tiling search or proof'},indent=2))

if __name__=='__main__': main()
