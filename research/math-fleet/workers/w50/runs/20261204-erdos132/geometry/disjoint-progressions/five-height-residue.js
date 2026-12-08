/* Degree two and three height screens. A finite-field specialization retains
   each generic site with its multiplicity; exceptional sites have affine
   projections and are deduplicated by exact rational function, not by reduction. */
'use strict';
const {grade:wo}=require('./five-height-words.js');
const {grade:ba,key}=require('./five-height-generic.js');
const {divZ,nztrim,diffZ}=require('../six-higher-model-nine-projection.js');
const {sc}=require('./rectangular-vertical.js');
const {unions}=require('./four-color-bank-cliques.js');
function make(h,sites=null,words=null){
 if(!sites)sites=ba(h,true).sites;if(!words)words=wo(h,true);
 const P=[[-2,0],[0,0],[2,0],[h-2,1],[h,1],[h+2,1]],N=P.map(([x,y])=>nztrim([BigInt(x*x),BigInt(y*y)]));
 const oldMap=new Map();for(let j=0;j<6;j++)for(let i=0;i<j;i++){
  const x=P[j][0]-P[i][0],y=P[j][1]-P[i][1],q=nztrim([BigInt(x*x),BigInt(y*y)]);oldMap.set(q.join(),q);
 }
 const old=[...oldMap.values()],knownLoc=new Set(sites.map(z=>z.loc));
 function position(text){
  const w=[...text].map(Number),g=[-1,-1,-1,-1],L=[];for(let j=0;j<6;j++){
   const k=Math.max(0,w[j]-4);if(g[k]<0){g[k]=j;continue;}const i=g[k];
   L.push({a:2*(P[j][0]-P[i][0]),b:2*(P[j][1]-P[i][1]),C:diffZ(diffZ(N[j],N[i]),k?[]:diffZ(old[w[j]],old[w[i]]))});
  }
  const u=L[0],v=L.find(l=>l.a*u.b!==l.b*u.a);if(!v)return null;
  const d=u.a*v.b-u.b*v.a,X=diffZ(sc(u.C,v.b),sc(v.C,u.b)),Y=diffZ(sc(v.C,u.a),sc(u.C,v.a));
  const D=[BigInt(d)],sD=[0n,BigInt(d)];
  if(!Y.length||!diffZ(Y,sD).length)return null;
  const loc=key(X,[],[],D)+'|'+key(Y,[],[],sD);return knownLoc.has(loc)?null:{X,Y,d,loc};
 }
 const exceptions=words.supports.filter(w=>w.p.length>=3).map(w=>{
  const entries=new Map();for(const t of w.words){const p=position(t);if(p)entries.set(p.loc,p);}
  return {p:w.p.map(BigInt),entries:[...entries.values()]};
 });
 function parse(x){const [txt,n]=x.split('/');return [...txt.split(':'),n].map(v=>v?v.split(',').map(Number):[]);}
 const strings=[...new Set(sites.flatMap(z=>z.fresh))],ids=new Map(strings.map((x,i)=>[x,i]));
 const labels=strings.map(parse),groups=sites.map(z=>z.fresh.map(x=>ids.get(x)));
 const locations=sites.map(z=>z.loc.split("|").map(parse)); return {h,P,old,labels,groups,locations,exceptions};
}
function prime(q){if(q<2)return false;for(let j=2;j*j<=q;j++)if(q%j===0)return false;return true;}
function pow(a,b,p){let v=1;while(b){if(b%2)v=v*a%p;a=a*a%p;b=Math.floor(b/2);}return v;}
const primes=Array.from({length:1500},(_,i)=>10007+4*i).filter(prime);
function modulus(h,f,extra,run=0,useEdges=false,saveCases=false){
 const F=f.map(Number);
 for(const p of primes){
  let roots=[];const mod=x=>(x%p+p)%p,at=(q,t)=>q.reduceRight((a,b)=>mod(a*t+Number(b)),0);
  for(let t=1;t<p;t++)if(at(F,t)===0)roots.push(t);if(!roots.length)continue;
  for(const t of roots){if(run){run--;continue;}
   const evalP=q=>at(q,t),inv=n=>pow(n,p-2,p),old=new Set(h.old.map(evalP));if(old.size!==5||old.has(0))continue;
   let bad=false;const value=([a,b,r,d])=>{
    const D=evalP(d);if(!D){bad=true;return 0;}const A=evalP(a),B=evalP(b),R=evalP(r),u=inv(D);
    if(!R||!B)return A*u%p;
    const v=pow(R,(p+1)/4,p),k=B*u%p*v%p;
    return (v*v%p===R?mod(A*u+k):A*u%p+p*k);
   };const vals=h.labels.map(value);if(bad)continue;
   const pts=useEdges?h.locations.map(q=>q.map(value)):[];
   if(bad)continue;
   const masks=h.groups.map(gr=>[...new Set(gr.map(j=>vals[j]).filter(k=>!old.has(k)))].sort((a,b)=>a-b));
   for(const r of extra){
    const D=mod(r.d);if(!D){bad=true;break;}const x=evalP(r.X)*inv(D)%p,y=evalP(r.Y)*inv(t*D%p)%p;
    const spokes=h.P.map(([u,v])=>mod((x-u)**2+(t*((y-v)**2%p))));const newset=[...new Set(spokes.filter(z=>!old.has(z)))].sort((a,b)=>a-b);
    if(newset.length<=3){masks.push(newset);if(useEdges)pts.push([x,y]);}
   }
   if(bad)continue;
   const U=unions([...new Map(masks.map(z=>[z.join(),z])).values()],3);let max=0;for(const s of U)max=Math.max(max,masks.filter(m=>m.every(e=>s.includes(e))).length);
   if(!useEdges)return {p,t,max};
   const sub=(a,b)=>mod(a%p-b%p)+p*mod(Math.floor(a/p)-Math.floor(b/p));
   const sq=e=>{const x=e%p,y=Math.floor(e/p);return [mod(x*x-y*y),mod(2*x*y)];};
   const ds=pts.map((u,i)=>pts.slice(0,i).map(v=>{const [a,b]=sq(sub(u[0],v[0])),[c,e]=sq(sub(u[1],v[1]));return mod(a+t*c)+p*mod(b+t*e);}));
   const limit=h.h?11:9;let survivors=0;const final=[],cases=[];
   for(const u of U){
    const ix=[];for(let k=0;k<masks.length;k++)if(masks[k].every(x=>u.includes(x)))ix.push(k);
    if(ix.length<limit)continue;if(saveCases)cases.push({u,pts:ix.map(k=>pts[k]),ix});const valid=new Set([...old,...u]);
    function possible(chosen,start,e){
     if(chosen.length>=limit)return true;
     for(let j=start;j<ix.length;j++){if(chosen.length+ix.length-j<limit)return false;
      const i=ix[j],nn=new Set(e);for(const k of chosen)if(!valid.has(ds[i][k]))nn.add(ds[i][k]);
      if(nn.size<=3-u.length&&possible([...chosen,i],j+1,nn))return true;
     }return false;
    }
    if(possible([],0,new Set())){survivors++;final.push({u,ix});}
   }
   return {p,t,max,survivors,final,...(saveCases?{cases,old:[...old],limit}: {})};
  }
 }throw Error('no good residue');
}
function grade(base,f,attempts=2,useEdges=false,saveCases=false){
 const p=f.map(BigInt),extra=new Map();for(const q of base.exceptions){
  if(q.p.length<p.length||!divZ(q.p,p))continue;
  for(const z of q.entries)extra.set(z.loc,z);
 }
 let best=null;for(let j=0;j<attempts;j++){
  const z=modulus(base,f,[...extra.values()],j,useEdges,saveCases);if(!best||(useEdges?best.survivors>z.survivors:best.max>z.max))best=z;
  if(best.max<(base.h?11:9)||(useEdges&&!best.survivors))break;
 }
 return {f,extra:extra.size,...best};
}
module.exports={make,primes,modulus,grade};
