'use strict';
const { angular,bank,angleGuard,matches,eliminateAngular }=require('./calibrated-pair-lines.js');
const { primitiveZ,gcdZ:gcd,divZ,prodZ:mul,diffZ:sub,nztrim,gbig }=require('../six-higher-model-nine-projection.js');
const O=[],I=[1n],scale=(p,c)=>nztrim(p.map(x=>x*BigInt(c))),add=(a,b)=>sub(a,scale(b,-1)),sq=p=>mul(p,p);
const domainQuot=(p,q)=>{const d=divZ(p,q);if(d===null)throw Error('inexact rational polynomial content');return nztrim(d);};
function isqrt(n){if(n<0n)return null;if(n<2n)return n;let u=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let v=(u+n/u)/2n;if(v>=u)return u*u===n?u:null;u=v;}}
function squareParts(p){
 if(!p.length)return {sq:I,free:O,roots:[O]};
 const f=primitiveZ(p),c=p.at(-1)/f.at(-1);
 let g=gcd(f,f.slice(1).map((x,i)=>BigInt(i+1)*x)),w=domainQuot(f,g),a=I,b=[c];
 for(let i=1;w.length>1;i++){
   const y=gcd(w,g),z=domainQuot(w,y);
   for(let j=0;j<Math.floor(i/2);j++)a=mul(a,z);
   if(i%2)b=mul(b,z);
   w=y;g=domainQuot(g,y);
 }
 if(sub(mul(sq(a),b),p).length)throw Error('invalid discriminant decomposition');
 const t=b.length<=1?isqrt(b[0]||0n):null;
 return {sq:a,free:b,roots:t===null?null:t?[ [t],[-t] ]:[O]};
}
function simultaneousPairs(ledger){
 const {model,seed,wild}=ledger,B=bank(model),geom=angular(model),S=B.templates[seed];
 const {pins,k,D,old}=geom,guard=angleGuard(old,D),[q0,q1,q2]=S.Q;
 const sqp=squareParts(sub(sq(q1),scale(mul(q0,q2),4))),events=new Map(),eventCache=new Map(),patterns=matches();
 function event(p){
   if(!p.length)throw Error('zero event');
   const prim=primitiveZ(p),key=prim.join(',');
   if(eventCache.has(key))return;
   const v=eliminateAngular(prim,guard);
   eventCache.set(key,true);
   if(v.length>1)events.set(v.join(','),v.map(String));
 }
 const out=[];
 for(const root of sqp.roots||[null]){
  const E=p=>[p,O],plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],minus=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])];
  const ext=(a,b)=>root===null?[a,b]:E(add(a,mul(b,root)));
  const times=(a,b)=>[add(mul(a[0],b[0]),mul(sqp.free,mul(a[1],b[1]))),add(mul(a[0],b[1]),mul(a[1],b[0]))];
  const by=(a,p)=>[mul(a[0],p),mul(a[1],p)],nn=a=>a[0].length||a[1].length;
  const norm=a=>root===null?sub(sq(a[0]),mul(sqp.free,sq(a[1]))):a[0];
  function normalized(polys,d){
    let g=primitiveZ(d);
    for(const v of polys)for(const q of v){if(g.length>1)g=gcd(g,q);}
    let V=[...polys.flat(),d].map(p=>domainQuot(p,g));
    const c=V.flat().reduce(gbig,0n)*(V.at(-1).at(-1)<0n?-1n:1n);
    if(c!==1n)V=V.map(p=>p.map(y=>y/c));
    return {coords:polys.map((_,i)=>V.slice(2*i,2*i+2)),d:V.at(-1)};
  }
  const den=scale(q2,2),sr=ext(scale(q1,-1),sqp.sq);
  function point(site,r,denom){
    return normalized([site.X,site.Y].map(([a,b])=>plus(E(mul(a,denom)),by(r,b))),mul(site.L,denom));
  }
  const fixed=pins.map(([x,y])=>normalized([E(x),E(y)],I)),spt=point(S,sr,den),origin=normalized([E(O),E(O)],I);
  function coordDist(a,b){
    const dx=minus(by(a.coords[0],b.d),by(b.coords[0],a.d)),dy=minus(by(a.coords[1],b.d),by(b.coords[1],a.d));
    return normalized([plus(times(dx,dx),by(times(dy,dy),[BigInt(k)]))],sq(mul(a.d,b.d)));
  }
  function hueDiff(a,b){return minus(by(a.coords[0],b.d),by(b.coords[0],a.d));}
  function coincident(a,b){return [0,1].every(i=>!nn(minus(by(a.coords[i],b.d),by(b.coords[i],a.d))));}
  const oldH=old.map(z=>normalized([E(z)],I)),circle=normalized([E(sq(D))],I);
  function hues(p){return fixed.map(t=>coordDist(p,t));}
  function rich(H,p){const fresh=[];
    for(const z of H)if(!oldH.some(h=>!nn(hueDiff(z,h)))&&!fresh.some(h=>!nn(hueDiff(z,h))))fresh.push(z);
    return fresh.length===3&&nn(hueDiff(coordDist(p,origin),circle));
  }
  const SH=hues(spt);
  if(!rich(SH,spt)){out.push({validSeed:false,candidates:0,triples:0});continue;}
  const extra=[],TN=[];
  for(const [id,j] of wild){
    const T=B.templates[id],[[i,l],[h,m]]=patterns[j];
    const [si,ti]=T.hues[h][1].length?[i,h]:[l,m];
    const [cc,ss]=S.hues[si],[ct,st]=T.hues[ti];
    const d=mul(st,S.L);
    if(!d.length)throw Error('degenerate two-spoke reconstruction');
    event(d);
    const r=plus(E(mul(sub(mul(cc,T.L),mul(ct,S.L)),den)),by(sr,mul(ss,T.L)));
    const tpt=point(T,r,mul(d,den)),H=hues(tpt),[kind,pin,hue,p2,h2]=T.tag;
    const conditions=[hueDiff(H[pin],oldH[hue])];
    if(kind==='two')conditions.push(hueDiff(H[p2],oldH[h2]));else conditions.push(hueDiff(H[p2],H[h2]));
    const failed=conditions.find(nn);
    if(failed){event(norm(failed));continue;}
    if(!rich(H,tpt)||coincident(tpt,spt)||extra.some(v=>coincident(v,tpt)))continue;
    extra.push(tpt);TN.push([id,j]);
  }
  const pts=[...fixed,spt,...extra],edge=pts.map((p,i)=>pts.slice(0,i).map(q=>coordDist(p,q)));
  let triples=0;
  for(let i=6;i<pts.length;i++)for(let j=i+1;j<pts.length;j++)for(let l=j+1;l<pts.length;l++){
    const indices=[0,1,2,3,4,5,i,j,l],hs=[];
    outer:for(const b of indices)for(const a of indices){
      if(a>=b)break;
      const h=edge[b][a];if(!hs.some(x=>!nn(hueDiff(h,x))))hs.push(h);
      if(hs.length===9)break outer;
    }
    if(hs.length<9)throw Error('nine generically calibrated sites use fewer than nine hues');
    for(let x=0;x<9;x++)for(let y=0;y<x;y++)event(norm(hueDiff(hs[x],hs[y])));
    triples++;
  }
  out.push({validSeed:true,candidates:extra.length,templates:TN,triples});
 }
 return {model,seed,wild:wild.length,branches:out,phaseEvents:[...events.values()]};
}
module.exports={squareParts,simultaneousPairs};
if(require.main===module){
 const input=JSON.parse(require('node:fs').readFileSync(process.argv[2]));
 console.log(JSON.stringify(simultaneousPairs(input)));
}
