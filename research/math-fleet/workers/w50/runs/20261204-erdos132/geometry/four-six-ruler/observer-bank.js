'use strict';
const Z=require('../symmetric-ruler/high-symbolic.js'),R=require('../symmetric-ruler/rational-observers.js'),P=require('../six-higher-model-nine-projection.js');
const block=32,z=Z.T,W=[...Array(block).fill(0n),1n],pins=[[],[1n],z,W],old=[];
for(let i=0;i<4;i++)for(let j=0;j<i;j++)old.push(Z.sq(Z.sub(pins[i],pins[j])));
const key=(n,d)=>R.key(R.rational(n.slice(),d.slice())),frac=(n,d)=>({n,d,k:key(n,d)}),one=[1n],cross=(a,b)=>Z.sub(Z.mul(a.n,b.d),Z.mul(b.n,a.d));
function bank(){
 const O=old.map(p=>frac(p,one)),known=new Set(O.map(o=>o.k)),rows=new Map(),witnesses=new Map();
 function add(X,D,anchor,L,w){const p=pins[anchor],H=Z.sub(Z.mul(L,Z.sq(D)),Z.sq(Z.sub(X,Z.mul(p,D)))),k=key(X,D)+'|'+key(H,Z.sq(D));
  if(!H.length)return;witnesses.set(w.join(),k);if(rows.has(k))return;
  const spokes=pins.map(q=>frac(Z.add(Z.mul(L,D),Z.mul(Z.sub(q,p),Z.sub(Z.mul(Z.add(p,q),D),Z.scale(X,2)))),D)),
  fresh=[...new Map(spokes.filter(v=>!known.has(v.k)).map(p=>[p.k,p])).values()];
  if(fresh.length>2)throw Error('wrong incidence construction');rows.set(k,{X,D,H,spokes,fresh,w});}
 for(let i=0;i<4;i++)for(let j=0;j<i;j++){const p=pins[i],q=pins[j],D=Z.scale(Z.sub(q,p),2);
  for(let a=0;a<6;a++)for(let b=0;b<6;b++)add(Z.add(Z.sub(Z.sq(q),Z.sq(p)),Z.sub(old[a],old[b])),D,i,old[a],['old',i,j,a,b]);
  for(let k=0;k<4;k++)for(let a=0;a<6;a++)add(Z.add(p,q),[2n],k,old[a],['mid',i,j,k,a]);}
 const all=[...rows.values()],forms=[...new Map([...O,...all.flatMap(s=>s.fresh)].map(p=>[p.k,p])).values()],ids=new Map(forms.map((v,i)=>[v.k,i]));
 const position=new Map([...rows.keys()].map((s,i)=>[s,i]));
 return {O,forms,witnesses:new Map([...witnesses].map(([w,k])=>[w,position.get(k)])),rows:all.map(q=>({...q,e:q.fresh.map(v=>ids.get(v.k))}))};}
function decode(p){const q=[];for(const [k,a]of p.entries())if(a){const i=k%block,j=Math.floor(k/block);if(i>=block/2)throw Error('Kronecker digit overflow');while(q.length<=j)q.push([]);while(q[j].length<=i)q[j].push(0n);q[j][i]=a;}return q;}
function slice(p,A,swap=false){const q=decode(p);if(!swap)return q.map(v=>P.atZ(v,A));const o=Array(Math.max(0,...q.map(v=>v.length))).fill(0n);for(let j=q.length-1;j>=0;j--)for(let i=0;i<o.length;i++)o[i]=o[i]*A+(q[j][i]||0n);return o;}
function catalogue(){const B=bank(),profiles=new Map();for(const p of B.rows){const k=p.e.join();if(!profiles.has(k))profiles.set(k,[]);profiles.get(k).push(p);}
 const groups=[...profiles].map(([k,p])=>[k,p.length]),norm=(p)=>p.reduce((a,v)=>a+(v<0n?-v:v),0n);
 let degree=0,size=0n;for(let i=0;i<B.forms.length;i++)for(let j=0;j<i;j++){const q=cross(B.forms[i],B.forms[j]),rect=decode(q);degree=Math.max(degree,rect.length-1,...rect.map(a=>a.length-1));size=size>norm(q)?size:norm(q);}
 return {rows:B.rows.length,forms:B.forms.length,groups:groups.length,extraCounts:B.rows.reduce((v,q)=>(v[q.e.length]=(v[q.e.length]||0)+1,v),{}),maximumSameFreshPair:Math.max(...groups.map(g=>g[1])),equalityBidegree:degree,coefficientOneNorm:String(size)};}
module.exports={Z,R,P,block,pins,old,frac,cross,bank,decode,slice,catalogue};