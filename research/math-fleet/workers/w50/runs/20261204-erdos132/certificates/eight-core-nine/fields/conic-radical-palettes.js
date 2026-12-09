'use strict';
const P=require('../moving/polynomial.js');
const {normTuple,genericGrade}=require('../moving/generic-extensions.js');
function banks(model,data,P,nt){const {add,sub,mul,scale,square,gcd,one}=P,[A,B,C]=model.form;const q=(x,y)=>add(add(scale(square(x),A),scale(mul(x,y),B)),scale(square(y),C));const dot=(u,v,r,s)=>add(add(scale(mul(u,r),2n*A),scale(mul(v,s),2n*C)),scale(add(mul(u,s),mul(v,r)),B));const str=a=>a.map(z=>z.join(',')).join('/');const points=new Map(),forms=[],byKey=new Map();function label(n,b,h,den){const el=b.length&&h.length?nt([sub(square(n),mul(square(b),h)),scale(mul(n,den),-2),square(den)]):nt([scale(n,-1),den]);let key=str(el);if(!byKey.has(key)){byKey.set(key,forms.length);forms.push(el)}return byKey.get(key)}const old=model.old.map(n=>label(n,[],[],one));for(let {point} of data.generic){const [x,y,dx,dy,d,H]=point.map(p=>p.map(BigInt));let center=nt([x,y,d]),r=dx.length?dx:dy,s=dx.length?dy:dx;let pt=str(center),mult=1;if(r.length&&H.length){let slope=nt([s,r]),sq=nt([mul(H,square(r)),square(d)]);pt+=':'+ +!!dx.length+':'+str(slope)+':'+str(sq);mult=2}if(points.has(pt))continue;const spoke=model.pins.map(([a,b])=>{let u=sub(x,mul(a,d)),v=sub(y,mul(b,d));return label(add(q(u,v),mul(H,q(dx,dy))),dot(u,v,dx,dy),H,square(d))});points.set(pt,{key:pt,mult,spoke,fresh:[...new Set(spoke.filter(k=>!old.includes(k)))],point});}return {old,points:[...points.values()],forms};}
function radicalCarrierFilters(model,bank,P){
 const {add,sub,mul,square,gcd,radical,quotient,one}=P;
 const forms=bank.forms.map(f=>f.map(p=>p.map(BigInt))),old=bank.old;
 const memo=new Map(),key=p=>p.join(',');
 let forbidden=one;
 for(let i=0;i<model.old.length;i++)for(let j=-1;j<i;j++)forbidden=mul(forbidden,j<0?model.old[i]:sub(model.old[i],model.old[j]));
 forbidden=radical(forbidden);
 const clean=f=>{if(f.length<=1)return f;const r=radical(f);return quotient(r,gcd(r,forbidden));};
 function resultant(i,j){
  if(i===j)return [];if(j<i)return resultant(j,i);
  const k=i+','+j;if(memo.has(k))return memo.get(k);
  let l=forms[i],r=forms[j];if(l.length<r.length)[l,r]=[r,l];const [a,b,c]=l,[d,e,f]=r;
  let v;if(l.length===2)v=sub(mul(a,e),mul(b,d));
  else if(r.length===2)v=add(sub(mul(a,square(e)),mul(b,mul(d,e))),mul(c,square(d)));
  else v=sub(square(sub(mul(a,f),mul(c,d))),mul(sub(mul(a,e),mul(b,d)),sub(mul(b,f),mul(c,e))));
  if(!v.length)throw Error('distinct minimal polynomials have zero resultant');v=clean(v);memo.set(k,v);return v;
 }
 function separate(polys){
  let bins=[];for(const f of polys){let carry=f;const out=[];for(const h of bins){const g=gcd(carry,h);if(g.length<=1){out.push(h);continue;}
    out.push(g);const a=quotient(h,g);if(a.length>1)out.push(a);carry=quotient(carry,g);}
    if(carry.length>1)out.push(carry);bins=out;}return bins;
 }
 const supports=new Map(),results=[];
 function keep(p){if(p.length>1)supports.set(key(p),p.map(String));}
 for(const p of bank.points.filter(x=>x.mult===2)){
  if(p.fresh.length!==3)throw Error('need three distinct new spoke orbits');
  const palette=[...old,...p.fresh];for(let i=old.length;i<palette.length;i++)for(let j=0;j<i;j++)keep(resultant(palette[i],palette[j]));
  const tests=bank.points.map(q=>{let support=[];for(const z of q.fresh)if(!palette.includes(z)){
   const polys=palette.map(t=>resultant(z,t)),union=polys.reduce((h,f)=>mul(h,quotient(f,gcd(h,f))),one);
   support=support.length?gcd(support,union):union;if(support.length===1)break;
  }return {support,weight:q.mult};});
  const universal=tests.reduce((s,x)=>s+(x.support.length?0:x.weight),0);
  if(universal>=11)throw Error('generic common palette has '+universal+' observers');
  const cells=separate(tests.filter(x=>x.support.length>1).map(x=>x.support));let exceptional=0;
  for(const cell of cells){const cap=universal+tests.reduce((s,x)=>s+(x.support.length>1&&gcd(cell,x.support).length===cell.length?x.weight:0),0);if(cap>=11){keep(cell);exceptional++;}}
  results.push({universal,exceptional});
 }
 return {results,supports:[...supports.values()]};
}
function conicBounds(model,data){const bank=banks(model,data,P,normTuple),rational=genericGrade(model,{...data,generic:bank.points.filter(p=>p.mult===1)}),radicals=radicalCarrierFilters(model,bank,P);return {rational,radicals};}
module.exports={conicBounds};
