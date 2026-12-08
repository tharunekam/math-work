'use strict';
const P=require('./projection.js');
const {data,add,sub,mul,sq,C,chi,scale,T,gcd,divide,key,seed}=P;
function enumerate(chart){
  const D=data(chart),records=[],generic=[];
  for(const [a,axis] of D.axes.entries())if(axis.h.length>=4){
    for(let h=0;h<axis.h.length;h++)for(let l=0;l<h;l++)for(let j=0;j<5;j++)for(let k=0;k<5;k++)if(j!==k){
      const S=seed(D.old,axis,h,j),n=sub(D.old[j],D.old[k]),d=sub(axis.h[l],axis.h[h]);
      // R_h=B-h_h*s and R_l=B-h_l*s, so s=(R_h-R_l)/(h_l-h_h).
      const den=mul(d,d),poly=add(add(mul(S.U,sq(n)),mul(S.V,mul(n,d))),mul(S.W,den));
      const B=add(mul(D.old[j],d),mul(axis.h[h],n));
      if(!sub(B,scale(d,2)).length)continue;
      const v=axis.v.map(x=>mul(x,n));
      const vals=D.old.map(o=>mul(o,d));
      for(const H of axis.h){const val=sub(B,mul(n,H));if(!vals.some(x=>!sub(val,x).length))vals.push(val)}
      const row={axis:a,h,l,j,k,n:key(n),d:key(d),p:key(P.prim(poly)),genericColors:vals.length};
      if(poly.length)records.push(row);
      else {
        const found=generic.some(r=>v.every((x,i)=>!sub(mul(x,r.den),mul(r.xy[i],d)).length));
        if(!found)generic.push({...row,xy:v,den:d,B,vals});
      }
    }
  }
  return {chart,records,generic};
}
module.exports={enumerate};
if(require.main===module)for(const chart of [0,4]){const R=enumerate(chart);console.log(JSON.stringify({chart,records:R.records.length,generic:R.generic.map(({xy,den,B,vals,...r})=>r)}))}
