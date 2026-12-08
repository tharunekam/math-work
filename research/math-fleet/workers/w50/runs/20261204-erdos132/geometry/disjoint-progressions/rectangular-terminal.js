/* Exact clique terminal in the surviving at-most-quadratic height fields. */
'use strict';
const {add,sc,sq,fixed,descriptor,projections}=require('./rectangular-vertical.js');
const {gcdZ,diffZ,prodZ}=require('../six-higher-model-nine-projection.js');
function irreducible(p){
 if(p.length===2)return true;if(p.length!==3)return false;
 const disc=p[1]**2n-4n*p[0]*p[2];if(disc<0n)return true;
 let s=0n;while((s+1n)**2n<=disc)s++;return s*s!==disc;
}
function grade(H,axis){
 const d=descriptor(H,axis),{records,atoms}=projections(d),details=[];
 for(const p of atoms){
  const zero=q=>gcdZ(p,q).length===p.length;
  const R=records.filter(r=>r.pool===null||r.pool.some(zero));if(R.length<11)continue;
  if(!irreducible(p))throw Error('reducible survivors must be split');
  const {P,S,D,L}=d,coords=P.map(([x,y])=>({X:fixed(x*D),Y:fixed(y*D)})).concat(R);
  const compat=R.map((a,i)=>R.slice(0,i).map(b=>{
   const v=add(sq(diffZ(a.X,b.X)),sc(sq(diffZ(a.Y,b.Y)),S));
   return L.some(w=>zero(diffZ(v,sc(w,D*D))));
  }));
  const cube=coords.length,tab=new Uint8Array(cube**3);
  for(let k=2;k<cube;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
   const a=coords[i],b=coords[j],c=coords[k];
   const det=diffZ(prodZ(diffZ(a.X,c.X),diffZ(b.Y,c.Y)),prodZ(diffZ(a.Y,c.Y),diffZ(b.X,c.X)));
   if(zero(det))for(const [u,v,w] of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])tab[(u*cube+v)*cube+w]=1;
  }
  const col=(a,b,c)=>tab[(a*cube+b)*cube+c];let best=0;
  function dig(chosen,start){
   best=Math.max(best,chosen.length);
   for(let i=start;i<R.length;i++){
    if(chosen.length+R.length-i<=best)return;
    if(chosen.some(j=>!compat[i][j]))continue;
    const prev=[0,1,2,3,4,5,...chosen.map(j=>j+6)];let reject=false;
    for(let j=1;j<prev.length&&!reject;j++)for(let k=0;k<j&&!reject;k++)if(col(prev[j],prev[k],i+6)){
     for(let l=0;l<k;l++)if(col(prev[j],prev[k],prev[l])){reject=true;break;}
    }
    if(!reject)dig([...chosen,i],i+1);
   }
  }
  dig([],0);details.push({polynomial:p.map(String),exteriorCandidates:R.length,maxExterior:best});
 }
 return {H,axis,details};
}
module.exports={irreducible,grade};
if(require.main===module)for(const H of [1,3,4])for(const axis of [0,1])console.log(JSON.stringify(grade(H,axis)));
