"use strict";
const {bank,multiplicity,specialize,rootCut,pg,pl,pd,pm,pp,mon,modp,inv,pow,ofroot,dec}=require("./six-higher-eight-pin-curve-sieve.js");
const eMap=new Map();function unknowns(chart){const B=bank(chart),{h}=chart,{L,M,merge,mult,addM}=B,one=new Map();addM(one,0,0,0,1);
 const zero=new Map(),sum=(a,b)=>merge(a,b),sub=(a,b)=>merge(a,b,-1),sc=(a,n)=>merge(zero,a,n),T=z=>[...z].map(([k,q])=>[...dec(k),q]);
 const all=L.map((R,r)=>{const a=[[sc(R,-3),one]];for(let i=0;i<L.length;i++)a.push([M[r][i],sc(R,-4),one]);
 for(let i=0;i<L.length;i++)for(let j=i;j<L.length;j++){if(i===j)a.push([merge(M[i][i],M[r][i],-4),R]);else{const d=sub(L[i],L[j]);a.push([mult(R,mult(d,d)),merge(M[i][j],mult(R,sum(L[i],L[j])),-2),R]);}}
 return a.map(P=>{for(const old of [zero,...L])while(P.length>1){const Q=Array(P.length-1);let v=P.at(-1);for(let i=P.length-2;i>=0;i--){Q[i]=v;v=merge(P[i],mult(v,old));}if(v.size)break;P=Q;}return P;}).filter(P=>P.length>1);});
 function resultant(p,q){const [C,B,A=zero]=p,[F,E,D=zero]=q;const w=sub(mult(B,F),mult(E,C));if(!A.size&&!D.size)return w;
 const v=sub(mult(A,F),mult(D,C)),u=sub(mult(A,E),mult(D,B));return sub(mult(v,v),mult(u,w));}
 return {...B,T,all,resultant};}
function makeSevenProbe(chart){const b=unknowns(chart),{all,G,T,resultant,comps}=b,h=chart.h,cache=new Map(),satur=new WeakMap();
 const get=(i,j,k,t)=>{if(i>k)return get(k,t,i,j);const id=[i,j,k,t].join();if(!cache.has(id))cache.set(id,T(resultant(all[i][j],all[k][t])));return cache.get(id);};
 const saturated=(F,p,s,swap)=>{let count=0;let stash=satur.get(F);if(!stash){stash=new Map();satur.set(F,stash);}for(const c of comps){let u=swap?c.x:c.y,v=swap?c.y:c.x;if(!v)continue;const w=modp(ofroot(c.kp,c.order)*inv[pow(s,u)]),D=Array(Math.abs(v)+1).fill(0);D[0]=modp(-(v>0?w:inv[w]));D[D.length-1]=1;if(pg(p,D).length===1)continue;
 if(!stash.has(c))stash.set(c,multiplicity(F,c,h));for(let k=0;k<stash.get(c);k++){const [Q,r]=pd(p,D);if(r.length)throw Error('bad exact binomial multiplicity');p=Q;count++;}}return [p,count];};
 function probe(s,swap,anchor1,anchor2,oldOnlyCase=false){const proj=swap?0:1,iy=1-proj;
 const old=G.map(g=>g.map(F=>specialize(F,s,swap,h)));
 const newval=all.map(q=>q.map(p=>{const terms=p.map(T),exp=terms.flat().map(a=>a[iy]),lo=Math.min(...exp),hi=Math.max(...exp);return terms.map(F=>{const v=Array(hi-lo+1).fill(0);for(const a of F)v[a[iy]-lo]=modp(v[a[iy]-lo]+a[3]*modp(ofroot(a[2],h)*pow(s,a[proj])));while(v.length&&!v.at(-1))v.pop();return v;});}));
 const mats=new Map(),pairs=new Map();function res(p,q){const [C,B,A=[]]=p,[F,E,D=[]]=q,w=pp(pm(B,F),pm(E,C),-1);
 if(p.length===2&&q.length===2)return w;const v=pp(pm(A,F),pm(D,C),-1),u=pp(pm(A,E),pm(D,B),-1);return pp(pm(v,v),pm(u,w),-1);}
 function strip(p){while(p.length&&!p[0])p=p.slice(1);return mon(p);}
 const against=(i,j,k)=>{const id=[i,j,k].join();if(!mats.has(id))mats.set(id,newval[k].map(p=>strip(res(newval[i][j],p))));return mats.get(id);};
 const pair=(k,l)=>{const id=[k,l].join();if(!pairs.has(id)){const q=[...old[k],...old[l]];for(let i=0;i<newval[k].length;i++)q.push(...against(k,i,l));pairs.set(id,[...new Map(q.map(z=>[z.join(),z])).values()]);}return pairs.get(id);};
 let tested=0,removed=0,empty=0,runs=0;const remaining=[];
 const initial=F=>{if(!F.length)return null;tested++;const [p,n]=saturated(F,specialize(F,s,swap,h),s,swap);removed+=n;if(p.length<2)empty++;return mon(p);};
 if(!oldOnlyCase){
  for(let i=0;i<all[anchor1].length;i++)for(let j=0;j<all[anchor2].length;j++){
   const p=initial(get(anchor1,i,anchor2,j));if(!p){remaining.push([i,j,'generic']);continue;}if(p.length<2)continue;
   let allp=p,onep=p;for(let k=0;k<G.length&&onep.length>1;k++)if(k!==anchor1&&k!==anchor2){
    const a=rootCut(onep,against(anchor1,i,k)),q=rootCut(a,against(anchor2,j,k));onep=pl(q,allp);allp=pg(allp,q);runs++;}
   if(onep.length>1)remaining.push([i,j,onep.length-1]);
  }
 }else for(let r=0;r<G.length;r++)for(let i=0;i<G[r].length;i++){
  const p=initial(G[r][i]);if(!p){remaining.push([r,i,'generic']);continue;}if(p.length<2)continue;
  const cache=new Map();const cutpair=(k,l)=>{if(k>l)[k,l]=[l,k];const id=k*8+l;if(!cache.has(id))cache.set(id,rootCut(p,pair(k,l)));return cache.get(id);};
  const others=Array.from({length:G.length},(_,j)=>j).filter(j=>j!==r);const A=cutpair(others[0],others[1]),B=cutpair(others[2],others[3]);if(A.length===1&&B.length===1)continue;
  const failed=[];for(let rare=0;rare<G.length;rare++){let a=p;const T=[];for(let k=0;k<G.length;k++)if(k!==r&&k!==rare)T.push(k);
   for(let offset=1;offset<T.length&&a.length>1;offset++)for(let z=0;z+offset<T.length&&a.length>1;z++){const k=T[z],l=T[z+offset];a=pg(a,cutpair(k,l));runs++;}
   if(a.length>1)failed.push(rare);
  }if(failed.length)remaining.push([r,i,failed]);}
 return {anchors:oldOnlyCase?[]:[anchor1,anchor2],tested,removed,empty,runs,remaining};}
 return {probe,all,G,get};}

module.exports={unknowns,makeSevenProbe};
