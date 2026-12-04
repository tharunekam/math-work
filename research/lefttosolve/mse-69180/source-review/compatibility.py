"""Conservative incident-pair lookup at any common physical lengths >= `minimum`.
Search filter is numeric. Final positive candidates must independently verify exact planes.
"""
import json,sys,time
import numpy as np
from scipy.optimize import linprog
from incident_clearance import load_mesh,nums
from port_check import BASE,generate,key,vraw,rotate,sgn

def main(minimum):
 start=time.time();rays,_=generate();meshes=load_mesh(); keys=sorted(rays);nr=len(keys);sy=json.load(open(BASE/'golden-icosahedral-symmetry.json'));mats=np.array([[nums(vraw(row)) for row in m] for m in sy['symmetry']['matrices']]); clear=np.full((nr,nr),255,dtype='uint8'); index={k:i for i,k in enumerate(keys)};raydirs=np.array([np.array(nums(v))*s/np.linalg.norm(nums(v)) for s,v in keys]);rounded={tuple(v.round(9)):i for i,v in enumerate(raydirs)}; rot=np.array([[rounded[tuple(v.round(9))] for v in raydirs@m.T] for m in mats]); assert all(len(set(row))==nr for row in rot);np.fill_diagonal(clear,0);ids=[rays[k][1] for k in keys];cos=raydirs@raydirs.T
 vertices=[];coeffs=[]
 for i,k in enumerate(keys):
  vv=[];rr=[]
  for v,t,cap in sorted(meshes[k]):vv.append([*(np.array(nums(v))+float(t)*minimum*raydirs[i]),1]);rr.append(-int(not cap))
  vv.append([*raydirs[i],0]);rr.append(0);vertices.append(np.asarray(vv));coeffs.append(np.asarray(rr))
 total=0; safe=0
 for i in range(nr):
  for j in np.flatnonzero(clear[i]==255):
   if clear[i,j]!=255: continue
   if ids[i]==ids[j]:good=False
   elif cos[i,j]<0.31:good=True # >71.94°, beyond 2 atan(0.625/0.85).
   else:
    res=linprog(np.zeros(4),A_ub=np.vstack((-vertices[i],vertices[j])),b_ub=np.r_[coeffs[i],coeffs[j]],bounds=[(None,None)]*4,method='highs');good=res.success
   aa=rot[:,i];bb=rot[:,j];clear[aa,bb]=clear[bb,aa]=int(good);safe+=int(good); total+=1
 assert np.all(clear!=255) and np.array_equal(clear,clear.T)
 (BASE/'compatible-rays.bin').write_bytes(clear.tobytes());meta={'minimum_length':minimum,'rows':nr,'ordered_safe':int(clear.sum()),'rotational_classes':total,'classes_safe':safe,'elapsed':time.time()-start,'order':'ascending sorted(keys) from port_check.generate(); first sign -1 then +1; each oriented ray normalized on first nonzero coordinate','numeric_search_filter_only':True};(BASE/'compatible-rays.json').write_text(json.dumps(meta,indent=1));print(meta,flush=True)
if __name__=='__main__':main(float(sys.argv[1]) if len(sys.argv)>1 else 15.)
