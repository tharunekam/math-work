'use strict';
const G=require('./generic-slice.js'),B=require('./observer-bank.js'),Z=B.Z,P=B.P;
function atRational(p,n,d){let a=0n,h=1n;for(let j=p.length-1;j>=0;j--){a=a*n+p[j]*h;h*=d;}return [a,h/d||1n];}
function rationalKernel(C,p,ids,labelIds){
 const v=-p[0],w=p[1],value=q=>{if(!q.length)return [0n,1n];return atRational(q,v,w);},R=(a,b)=>{if(!b)throw Error('undefined value');const h=P.gbig(a,b)*(b<0n?-1n:1n);return [a/h,b/h];},div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>R(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),sq=a=>mul(a,a),mul4=a=>R(4n*a[0],a[1]),key=a=>a.join();
 const H=labelIds.map(i=>div(value(C.f[i].n),value(C.f[i].d))),labels=new Set(H.map(key)),rows=[];
 const occupied=new Set();for(const i of ids){const a=C.geom[i],D=value(a.D),x=div(value(a.X),D),h=div(value(a.H),sq(D));if(!h[0])continue;const k=key(x)+'|'+key(h);if(!occupied.has(k)){occupied.add(k);rows.push({i,x,h,weight:labels.has(key(mul4(h)))?2:1});}}
 function compatible(a,b){const m=add(sq(sub(a.x,b.x)),add(a.h,b.h)),r=mul4(mul(a.h,b.h));return H.some(k=>key(sq(sub(m,k)))===key(r));}
 return grade(rows,compatible);
}
function grade(rows,compatible){const w=rows.map(q=>q.weight),sum=ids=>ids.reduce((n,i)=>n+w[i],0),total=w.reduce((a,b)=>a+b,0);if(total<13)return {unsigned:rows.length,internal:total,hit:false};
 const a=rows.map(()=>[]);for(let i=0;i<a.length;i++)for(let j=0;j<i;j++)a[i][j]=compatible(rows[i],rows[j]);function visit(ids,n){if(n>=13)return true;let bound=n+sum(ids);
  for(let j=0;j<ids.length&&bound>=13;j++){const i=ids[j];if(visit(ids.slice(j+1).filter(k=>a[k][i]),n+w[i]))return true;bound-=w[i];}return false;}
 return {unsigned:rows.length,internal:total,hit:visit(rows.map((_,i)=>i),0)};
}
function polynomialKernel(C,p,ids,labelIds){
 const k=C.get(p),test=q=>{const g=C.gcd(k,C.get(q));if(g===C.one)return false;if(g===k)return true;const e=Error('split');e.factor=C.items[g].p;throw e;},H=labelIds.map(i=>C.f[i]),rows=[];
 for(const i of ids){const a=C.geom[i];if(test(a.H))continue;if(rows.some(r=>C.gcd(k,C.diff(r.sp[0],a.sp[0]))===k&&C.gcd(k,C.diff(r.sp[1],a.sp[1]))===k))continue;
  const d2=Z.sq(a.D),vert=Z.scale(a.H,4),weight=H.some(z=>test(Z.sub(Z.mul(vert,z.d),Z.mul(z.n,d2))))?2:1;rows.push({...a,i,d2,weight});}
 function compatible(a,b){const d=Z.mul(a.D,b.D),d2=Z.sq(d),delta=Z.sub(Z.mul(a.X,b.D),Z.mul(b.X,a.D)),m=Z.add(Z.sq(delta),Z.add(Z.mul(a.H,b.d2),Z.mul(b.H,a.d2))),r=Z.scale(Z.mul(Z.mul(a.H,b.H),d2),4);
  return H.some(k=>test(Z.sub(Z.sq(Z.sub(Z.mul(m,k.d),Z.mul(k.n,d2))),Z.mul(r,Z.sq(k.d)))));}
 return grade(rows,compatible);
}
function fiber(C,p,ids,H){try{const g=p.length===2?rationalKernel(C,p,ids,H):polynomialKernel(C,p,ids,H);return [{degree:p.length-1,...g}];}
 catch(e){if(!e.factor)throw e;const h=P.divZ(p,e.factor);return [...fiber(C,e.factor,ids,H),...fiber(C,h,ids,H)];}}
function highBatch(C,start,end){const hits=[],stats={raw:0,polynomial:0,graded:0,maxUnsigned:0,maxInternal:0};
 for(let i=start;i<end;i++){const q=G.high(C,i);if(q.free>=7)throw Error('unrestricted palette');for(const row of q.large){
  stats.raw++;const p=row.p.map(BigInt),H=[0,1,2,3,4,5,...C.rows[i]];if(p.length>2)stats.polynomial++;
  for(const v of fiber(C,p,row.ids,H)){stats.graded++;stats.maxUnsigned=Math.max(stats.maxUnsigned,v.unsigned);stats.maxInternal=Math.max(stats.maxInternal,v.internal);if(v.hit)hits.push({seed:i,p:row.p,ids:row.ids,geometry:v});}}}
 return {start,end,stats,hits};}
module.exports={atRational,rationalKernel,polynomialKernel,grade,fiber,highBatch};