"""Reconstruct each surviving signed disjoint host and apply independently verified defect tables."""
import argparse,base64,json,sys,zlib
from collections import Counter
from hashlib import sha256
from pathlib import Path

def check(x,msg):
    if not x:raise ValueError(msg)

def read(p):return json.loads(p.read_bytes())

def digits(x):return [x//3**k%3 for k in reversed(range(7))]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('canonical','geometry','screen','output','candidate-tables'):p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--mask',type=Path,action='append',required=True)
    a=p.parse_args();sys.path.insert(0,str(a.geometry.resolve()))
    from verify_wide import source_table,rep,neg,line,sub
    from advance import direct_table
    corpus=read(a.screen);check(corpus['checked_signs']==1120,'Incomplete prior census')
    base=source_table(a.canonical,323);D0=dict(base);G=line(1446,410);seed=list(map(digits,(0,1446,sub(410,1446))))
    for r in G-{rep(410)}:
        for u in (r,neg(r)):check(D0.setdefault(u,410)==410,'Conflicting signed root')
    masks={}
    for path in a.mask:
        r=read(path);b=zlib.decompress(base64.b64decode(r['bitmask_zlib_base64']));h=sha256(b).hexdigest()
        check(h==r['bitmask_sha256'],'Changed mask');masks[h]=b
    rows=[];live=[];tables=[]
    for idx,assignment in corpus['remaining_after_both']:
        v,w,sw,sv=assignment;D=direct_table(D0,seed,{'vertex_a':digits(w),'vertex_v':digits(v),'signs':[sw,sv]})
        H=G|{w}
        for g in G:H|=line(w,g)
        conflicts=[]
        for r,s in sorted(D.items()):
            if r!=rep(r):continue
            pos=2187*r+s
            for h,b in masks.items():
                if b[pos//8]&(1<<(pos%8)):conflicts.append([r,s,h])
        if conflicts:rows.append([idx,assignment,conflicts])
        else:
            live.append([idx,assignment])
            tables.append({'key':'v410-'+str(idx),'difference_from_base':sorted((r,s)for r,s in D.items()if r not in base),'complete_vector_host':sorted(H)})
    report={'sample':323,'direction':1446,'sum':410,'signed_orientations':1120,'input_positive':len(corpus['remaining_after_both']),'signed_input_sha256':sha256(a.screen.read_bytes()).hexdigest(),
            'physical_mask_commits':['eceb15dce9cc80145c037da38620eb12993b413f','60a28d4da02be5c6936197affe713fafc9512f70','4ddcedada83934134b226e074c64abefb78dcf1c','8d6416dd294b89a3d8a3bc5eb55c02fe5816479e'],
            'mask_sha256':list(masks),'new_rejections':rows,'remaining_after_all':live,'ambient_completion_proved':False}
    a.output.write_text(json.dumps(report,sort_keys=True,separators=(',',':'))+'\n');a.candidate_tables.write_text(json.dumps(tables,sort_keys=True,separators=(',',':'))+'\n')
    print('Signed host frontier',len(rows),'new restrictions;',len(live),'unresolved',flush=True)
if __name__=='__main__':main()
