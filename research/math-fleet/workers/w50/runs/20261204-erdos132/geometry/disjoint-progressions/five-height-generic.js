/* Symbolic observer bank over the rational function field Q(S), S the height squared.
   The positive and negative roots of every quadratic intersection are retained even
   when the formal branch has no real point at a given height. */
'use strict';
const {nztrim,primitiveZ,gbig,gcdZ,divZ,diffZ,prodZ}=require('../six-higher-model-nine-projection.js');
const {add,sc,sq,fixed}=require('./rectangular-vertical.js');
const {unions}=require('./four-color-bank-cliques.js');
const s=[0n,1n],one=[1n];
const timesS=p=>p.length?[0n,...p]:[];
function coeff(p){return p.reduce(gbig,0n);}
function smallSquarefree(x){
 let z=x<0n?-x:x,b=1n;
 for(let p=2n;p*p<=z;p++)while(z%(p*p)===0n){z/=p*p;b*=p;}
 return [b,x<0n?-z:z];
}
function radical(Z){
 if(!Z.length)return {r:[],b:[]};
 const p=primitiveZ(Z),k=Z.at(-1)/p.at(-1),[scale,k0]=smallSquarefree(k);
 const g=gcdZ(p,p.slice(1).map((a,i)=>a*BigInt(i+1)));
 const f=g.length>1?divZ(g,gcdZ(g,g.slice(1).map((a,i)=>a*BigInt(i+1)))):one;
 const r=sc(divZ(p,sq(f)),k0),b=sc(f,scale);
 if(diffZ(Z,prodZ(r,sq(b))).length)throw Error('radicand decomposition');
 return {r,b};
}
function key(A,B,r,D){
 if(!r.length||!B.length){r=[];B=[];}else if(r.length===1&&r[0]===1n){A=add(A,B);B=[];r=[];}
 const f=gcdZ(D,gcdZ(A,B));if(f.length>1){A=divZ(A,f);B=divZ(B,f);D=divZ(D,f);}
 let g=gbig(coeff(D),gbig(coeff(B),coeff(A)));if(D.at(-1)<0n)g=-g;
 A=A.map(x=>x/g);B=B.map(x=>x/g);D=D.map(x=>x/g);
 return A.join()+':'+B.join()+':'+r.join()+'/'+D.join();
}
function grade(h,includeSites=false){
 const P=[[-2,0],[0,0],[2,0],[h-2,1],[h,1],[h+2,1]];
 const n=P.map(([x,y])=>nztrim([BigInt(x*x),BigInt(y*y)])),vals=new Map(),eq=[];
 for(let i=0;i<6;i++)for(let j=0;j<i;j++){
  const x=P[i][0]-P[j][0],y=P[i][1]-P[j][1],v=nztrim([BigInt(x*x),BigInt(y*y)]);
  eq.push({a:2*x,b:2*y,C:diffZ(n[i],n[j])});vals.set(v.join(),v);
 }
 const old=[...vals.values()],oldKeys=new Set(old.map(p=>key(p,[],[],one)));
 if(old.length!==5)throw Error('base palette');
 const diffs=[...new Map(old.flatMap(u=>old.map(v=>{const d=diffZ(u,v);return [d.join(),d];}))).values()];
 const seen=new Set(),sites=[],zero=key([],[],[],one),unity=key(one,[],[],one);let raw=0;
 function put(U,W,B,E,r,D){
  raw++;const ky=key(W,E,r,D);if(ky===zero||ky===unity)return;
  const loc=key(U,B,r,D)+'|'+ky;if(seen.has(loc))return;seen.add(loc);
  const dd=sq(D),h2=add(sq(B),timesS(sq(E))),norm=prodZ(h2,r),newvals=[];
  for(const [x,y] of P){
   const u=diffZ(U,sc(D,x)),w=diffZ(W,sc(D,y));
   const rad=sc(add(prodZ(u,B),timesS(prodZ(w,E))),2);
   const base=add(add(sq(u),timesS(sq(w))),norm);
   const sw=key(base,rad,r,dd);if(sw===zero)return;
   if(!oldKeys.has(sw)&&!newvals.includes(sw))newvals.push(sw);
   if(newvals.length>3)return;
  }
  sites.push({loc,fresh:newvals.sort()});
 }
 for(const {a,b,C} of eq)for(const delta of diffs)for(let i=0;i<6;i++){
  const [x,y]=P[i],F=nztrim([BigInt(a*a),BigInt(b*b)]),D=timesS(F);
  const off=diffZ(diffZ(C,delta),nztrim([BigInt(a*x),BigInt(b*y)]));
  const U=add(sc(D,x),timesS(sc(off,a))),W=add(sc(D,y),timesS(sc(off,b)));
  for(const R of old){
   const Z=timesS(diffZ(prodZ(R,F),sq(off))),{r,b:fac}=radical(Z);
   for(const t of (r.length?[1,-1]:[1]))put(U,W,timesS(sc(fac,t*b)),sc(fac,-t*a),r,D);
  }
 }
 for(let j=0;j<eq.length;j++)for(let i=0;i<j;i++){
  const p=eq[i],q=eq[j],t=p.a*q.b-q.a*p.b;if(!t)continue;
  put(timesS(diffZ(sc(p.C,q.b),sc(q.C,p.b))),diffZ(sc(q.C,p.a),sc(p.C,q.a)),[],[],[],sc(s,t));
 }
 const masks=[...new Map(sites.map(z=>[z.fresh.join('|'),z.fresh])).values()];
 const groups=unions(masks,3);let max=0,byFresh=[0,0,0,0];for(const p of sites)byFresh[p.fresh.length]++;
 for(const u of groups)max=Math.max(max,sites.filter(p=>p.fresh.every(x=>u.includes(x))).length);
 return {h,...(includeSites?{sites}:{}),raw,distinctConstructions:seen.size,bank:sites.length,byFresh,masks:masks.length,palettes:groups.length,max};
}
module.exports={smallSquarefree,radical,key,grade};
if(require.main===module)for(const h of [0,1])console.log(JSON.stringify(grade(h)));
