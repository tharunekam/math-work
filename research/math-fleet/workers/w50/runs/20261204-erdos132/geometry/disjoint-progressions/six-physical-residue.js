/* Necessary finite-field compatibility test on six-colour physical Gram fibers.
   Rank-two observer projections are merged only after exact equality in Q(s).
   Rank-one circle intersections retain two copies even at a modular double root. */
'use strict';
const {chart}=require('./six-number-field.js');
const {primes}=require('./five-height-residue.js');
const {unions}=require('./four-color-bank-cliques.js');
function pow(a,k,p){let v=1;while(k){if(k%2)v=v*a%p;a=a*a%p;k=Math.floor(k/2);}return v;}
function grade(shape,attempt=0,wordList=null){
 const g=chart(shape),{F,k,m,D,P,N,E,old}=g,{zero,one,add,sub,sc,mul,div,is0,sq}=F;
 const det=(a,b)=>sub(mul(a.a,b.b),mul(a.b,b.a));
 const deps=E.map(a=>E.map(b=>is0(det(a,b))));let selected;
 for(const p of primes){const mod=x=>(x%p+p)%p;
  for(let t=0;t<p;t++){if(shape.p.reduceRight((a,b)=>mod(a*t+b),0))continue;
   let bad=false;const ev=q=>{const v=Number(q.at(-1)%BigInt(p));if(!v){bad=true;return 0;}return q.slice(0,-1).reduceRight((a,c)=>mod(t*a+Number(c%BigInt(p))),0)*pow(mod(v),p-2,p)%p;};
   const e=E.map(r=>({a:ev(r.a),b:ev(r.b),C:ev(r.C)})),o=old.map(ev),w=ev(D);
   if(bad||!w||o.includes(0)||new Set(o).size!==6||e.some((a,i)=>(!a.a&&!a.b)||e.some((b,j)=>(mod(a.a*b.b-a.b*b.a)===0)!==deps[i][j])))continue;
   if(attempt){attempt--;continue;}selected={p,t,w,ev,mod,e,o};break;
  }if(selected)break;
 }if(!selected)throw Error('no residue');const {p,t,w,ev,mod,e,o}=selected,z=ev(k),r=ev(m),pin=P.map(pt=>pt.map(ev)),known=new Set(o);
 const invert=Array(p).fill(0);invert[1]=1;for(let j=2;j<p;j++)invert[j]=p-Math.floor(p/j)*invert[p%j]%p;
 const plus=(a,b)=>mod(a%p+b%p)+p*mod(Math.floor(a/p)+Math.floor(b/p));
 const minus=(a,b)=>mod(a%p-b%p)+p*mod(Math.floor(a/p)-Math.floor(b/p));
 const scale=(a,n)=>mod((a%p)*n)+p*mod(Math.floor(a/p)*n);
 const times=(a,b)=>{const x=a%p,y=Math.floor(a/p),u=b%p,v=Math.floor(b/p);return mod(x*u-y*v)+p*mod(x*v+y*u);};
 const norm=(a,b)=>plus(times(a,a),plus(scale(times(a,b),2*z),scale(times(b,b),r)));
 const lineId=(i,j)=>j*(j-1)/2+i,rloc=new Map(),cloc=new Map();let words=0,dense=0,radial=0;
 function put(v,arr){const vals=pin.map(([x,y])=>norm(minus(v[0],x),minus(v[1],y)));
  const fresh=[...new Set(vals.filter(e=>!known.has(e)))].sort((a,b)=>a-b);if(fresh.length<=2)arr.push({v,fresh});
 }
 function inspect(wd){
  words++;const gs=[-1,-1,-1],L=[];
  for(let j=0;j<6;j++){const h=Math.max(0,wd[j]-5);if(gs[h]<0){gs[h]=j;continue;}
   const i=gs[h],di=lineId(i,j),a=e[di];L.push({a:a.a,b:a.b,C:mod(a.C-(h?0:o[wd[j]]-o[wd[i]])),di,i,j,h});
  }
  const u=L[0],v=L.find(a=>!deps[u.di][a.di]);
  function exact(a){const b=E[a.di];return {...b,C:a.h?b.C:sub(b.C,sub(old[wd[a.j]],old[wd[a.i]]))};}
  if(v){
   const d=mod(u.a*v.b-u.b*v.a),K=mod(u.C*v.b-v.C*u.b)*invert[d]%p,T=mod(v.C*u.a-u.C*v.a)*invert[d]%p;
   if(L.some(q=>mod(q.a*K+q.b*T)!==q.C))return;
   const x=mod(r*K-z*T)*invert[w]%p,y=mod(T-z*K)*invert[w]%p;
   if(gs[0]>=0){const i=gs[0];if(norm(mod(x-pin[i][0]),mod(y-pin[i][1]))!==o[wd[i]])return;}
   dense++;const a=exact(u),b=exact(v),dd=det(a,b),k1=div(sub(mul(a.C,b.b),mul(b.C,a.b)),dd),k2=div(sub(mul(b.C,a.a),mul(a.C,b.a)),dd);
   const xx=div(sub(mul(m,k1),mul(k,k2)),D),yy=div(sub(k2,mul(k,k1)),D);
   const key=xx.join()+','+yy.join();if(rloc.has(key))return;
   if([0,3].some(j=>is0(sub(mul(sub(xx,P[j][0]),sub(P[j+1][1],P[j][1])),mul(sub(yy,P[j][1]),sub(P[j+1][0],P[j][0]))))))return;
   const A=[];put([x,y],A);rloc.set(key,A);return;
  }
  if(gs[0]<0)return;if(L.some(q=>u.a?mod(u.a*q.C-q.a*u.C)!==0:mod(u.b*q.C-q.b*u.C)!==0))return;
  radial++;const i=gs[0],a=exact(u),[x0,y0]=P[i],l1=add(a.a,mul(k,a.b)),l2=add(mul(k,a.a),mul(m,a.b));
  const ff=add(mul(l1,a.a),mul(l2,a.b)),off=sub(a.C,add(mul(l1,x0),mul(l2,y0))),ratio=div(off,ff);
  const mid=[add(x0,mul(a.a,ratio)),add(y0,mul(a.b,ratio))],rad=mul(D,sub(mul(old[wd[i]],ff),sq(off))),dff=mul(D,ff);
  const vx=div(sc(l2,-1),dff),vy=div(l1,dff),key=[...mid,mul(sq(vx),rad),mul(sq(vy),rad),mul(mul(vx,vy),rad)].map(e=>e.join()).join('|');
  if(cloc.has(key))return;
  const Z=ev(rad),s=pow(Z,(p+1)/4,p);const sr=s*s%p===Z?s:s*p,arr=[];
  for(const sign of (is0(rad)?[1]:[1,-1]))put([plus(ev(mid[0]),scale(sr,sign*ev(vx))),plus(ev(mid[1]),scale(sr,sign*ev(vy)))],arr);
  cloc.set(key,arr);
 }
 const wd=[];function dfs(k){if(wd.length===6){inspect(wd);return;}for(let j=0;j<Math.min(8,7+k);j++){wd.push(j);dfs(Math.max(k,j-5));wd.pop();}}
 if(wordList){for(const w of wordList)inspect([...w].map(Number));}else dfs(0);const all=[...rloc.values(),...cloc.values()].flat(),masks=all.map(a=>a.fresh),U=unions([...new Map(masks.map(x=>[x.join(),x])).values()],2);
 let cap=0,tests=0,survive=0;
 const ds=all.map((a,i)=>all.slice(0,i).map(b=>norm(minus(a.v[0],b.v[0]),minus(a.v[1],b.v[1]))));
 for(const u of U){const ix=[];for(let i=0;i<all.length;i++)if(masks[i].every(v=>u.includes(v)))ix.push(i);cap=Math.max(cap,ix.length);
  if(ix.length<11)continue;tests++;const use=new Set([...known,...u]);
  function go(picked,j,ex){if(picked.length>=11)return true;
   for(;j<ix.length;j++){if(picked.length+ix.length-j<11)return false;const v=ix[j],n=new Set(ex);
    for(const a of picked)if(!use.has(ds[v][a]))n.add(ds[v][a]);if(n.size<=2-u.length&&go([...picked,v],j+1,n))return true;
   }return false;
  }if(go([],0,new Set()))survive++;
 }
 return {p,t,id:shape.id,f:shape.p,words,dense,radial,rational:rloc.size,circles:cloc.size,bank:all.length,cap,tests,survive};
}
module.exports={grade};
