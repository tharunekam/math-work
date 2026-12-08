'use strict';
const P=require('./projection.js'),twoOld=require('./two-old-axial.js');
const {sub,add,mul,sq,C,chi,scale,T,key}=P;
function det2(a,b,c,d){return sub(mul(a,d),mul(b,c))}
function cramer(p,i,j,k,vals,d){
  const [a,b]=p[i],[c,e]=p[j],[f,g]=p[k];
  const x=sub(c,a),y=sub(e,b),z=sub(f,a),v=sub(g,b),det=det2(x,y,z,v);
  const L=sub(vals[0],vals[1]),H=sub(vals[0],vals[2]),X=det2(L,y,H,v),Y=det2(x,L,z,H);
  return {M:mul(det,d),B:add(mul(vals[0],det),add(mul(a,X),mul(b,Y))),X,Y};
}
function radial(c) {
  const {M,B,X,Y}=c;
  return sub(mul(chi,sub(mul(scale(M,4),sub(B,M)),sq(X))),sq(sub(scale(Y,2),mul(T,X))));
}
function predicted(p,{B,X,Y}){return p.map(([v,w])=>sub(B,add(mul(X,v),mul(Y,w))))}
function equalFraction(p,q,r,s){return !sub(mul(p,s),mul(r,q)).length}
function generic(chart,r){
  const D=P.data(chart),known=r.vals,sites=[];
  for(let i=0;i<6;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    for(const L of known)for(const H of known)for(const G of known){
      const c=cramer(D.p,i,j,k,[L,H,G],r.den);
      if(!c.M.length)throw Error('collinear generic pins');
      if(!sub(c.B,scale(c.M,2)).length||radial(c).length)continue;
      const extra=[];
      for(const v of predicted(D.p,c)){
        if(!known.some(K=>equalFraction(v,c.M,K,r.den))&&!extra.some(w=>!sub(v,w).length))extra.push(v);
      }
      if(extra.length>1)continue;
      if(sites.some(q=>equalFraction(c.X,c.M,q.X,q.M)&&equalFraction(c.Y,c.M,q.Y,q.M)))continue;
      sites.push({...c,extra});
    }
  }
  return sites;
}
module.exports={cramer,radial,predicted,equalFraction,generic};
if(require.main===module)for(const chart of [0,4])for(const r of twoOld.enumerate(chart).generic){
  const sites=generic(chart,r);
  console.log(JSON.stringify({chart,axis:r.axis,h:r.h,l:r.l,j:r.j,k:r.k,sites:sites.length,withoutExtra:sites.filter(s=>!s.extra.length).length}));
}
