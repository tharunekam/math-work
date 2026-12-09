/* Generic one-parameter saturation for the nonparallel reflected seven-colour shapes.
   d is horizontal center displacement, S the positive vertical metric coefficient.
   At a collision either d=1, or S is a rational quadratic function of d. */
'use strict';
const {nztrim,primitiveZ,gcdZ,divZ,prodZ,diffZ,gbig}=require('../six-higher-model-nine-projection.js');
const {add,sc,sq,fixed}=require('./rectangular-vertical.js');
function charts(){
 const A=[[1,0,0,1],[4,0,0,4],[0,0,1,0],[0,0,1,4],[4,-4,1,0],[4,4,1,0],[1,-2,1,1],[1,2,1,1]],by=new Map();
 for(let j=0;j<8;j++)for(let i=0;i<j;i++){const r=A[j].map((v,k)=>BigInt(v-A[i][k]));if(!r[3])continue;
  let g=r.reduce(gbig,0n);if(r[3]<0n)g=-g;const q=r.map(x=>x/g);if(q[1]<0n)q[1]=-q[1];
  by.set(q.join(),{d:[0,1],K:Number(q[3]),J:q.slice(0,3).map(v=>Number(-v))});
 }
 return [{d:[1],K:1,J:[0,1]},...by.values()];
}
const mod=p=>x=>(x%p+p)%p;
function pow(a,k,p){let r=1;while(k){if(k%2)r=r*a%p;a=a*a%p;k=Math.floor(k/2);}return r;}
function canonical(a,b){if(!a.length)return '0/1';const g=gcdZ(a,b);a=divZ(a,g);b=divZ(b,g);
 let c=gbig(a.reduce(gbig,0n),b.reduce(gbig,0n));if(b.at(-1)<0n)c=-c;return a.map(x=>x/c).join()+'/'+b.map(x=>x/c).join();}
function grade(ch,prime=10007){
 const d=nztrim(ch.d.map(BigInt)),K=BigInt(ch.K),J=nztrim(ch.J.map(BigInt)),P=[[[ -1n],-1],[[],0],[[1n],1],[diffZ(d,[1n]),1],[d,0],[add(d,[1n]),-1]];
 if(!J.length||J.length===1&&J[0]<=0n)return {ch,empty:true};
 const norm=(x,y)=>add(sc(sq(x),K),sc(J,y*y)),N=P.map(([x,y])=>norm(x,y)),E=[],O=new Map();
 for(let j=0;j<6;j++)for(let i=0;i<j;i++){
  const a=diffZ(P[j][0],P[i][0]),b=P[j][1]-P[i][1],v=norm(a,b);O.set(v.join(),v);
  E.push({a:sc(a,2),b:2*b,C:diffZ(N[j],N[i])});
 }
 const old=[...O.values()];if(old.length!==7||old.some(q=>!q.length))return {ch,empty:true};
 const md=mod(prime),at=(q,s)=>q.reduceRight((n,x)=>md(n*s+Number(x)),0),id=(i,j)=>j*(j-1)/2+i;
 let sample;
 for(let s=3;s<100;s++){const e=E.map(q=>({a:at(q.a,s),b:md(q.b),C:at(q.C,s)})),o=old.map(q=>at(q,s)),j=at(J,s);
  if(!j||o.includes(0)||new Set(o).size!==7)continue;
  if(E.some((q,i)=>E.some((r,l)=>diffZ(sc(q.a,r.b),sc(r.a,q.b)).length&&md(e[i].a*e[l].b-e[l].a*e[i].b)===0)))continue;
  sample={s,e,o,j};break;
 }if(!sample)throw Error('no regular specialization');
 const {s,e,o,j}=sample,pin=P.map(([x,y])=>[at(x,s),y]),iv=Array(prime).fill(0);iv[1]=1;for(let i=2;i<prime;i++)iv[i]=prime-Math.floor(prime/i)*iv[prime%i]%prime;
 const locations=new Map(),word=[];let raw=0;
 function exact(i,from,to,grp){const a=E[i];return {a:a.a,b:a.b,C:grp?a.C:diffZ(a.C,diffZ(old[word[to]],old[word[from]]))};}
 function inspect(){
  const gs=[-1,-1],L=[];
  for(let n=0;n<6;n++){const g=word[n]===7?1:0;if(gs[g]<0){gs[g]=n;continue;}const i=gs[g],h=id(i,n),a=e[h];L.push({a:a.a,b:a.b,C:md(a.C-(g?0:o[word[n]]-o[word[i]])),h,i,n,g});}
  const u=L[0],v=L.find(q=>md(q.a*u.b-q.b*u.a));if(!v)return;
  const D=md(u.a*v.b-v.a*u.b),A=md(u.C*v.b-v.C*u.b)*iv[D]%prime,B=md(v.C*u.a-u.C*v.a)*iv[D]%prime;
  if(L.some(l=>md(l.a*A+l.b*B)!==l.C))return;
  const px=A*iv[ch.K]%prime,py=B*iv[j]%prime,val=pin.map(([x,y])=>md(ch.K*(px-x)**2+md(j*(py-y))*md(py-y)));
  if(val.some((x,i)=>word[i]===7?x!==val[gs[1]]:x!==o[word[i]]))return;
  raw++;const a=exact(u.h,u.i,u.n,u.g),b=exact(v.h,v.i,v.n,v.g),det=diffZ(sc(a.a,b.b),sc(b.a,a.b)),X=diffZ(sc(a.C,b.b),sc(b.C,a.b)),Y=diffZ(prodZ(b.C,a.a),prodZ(a.C,b.a));
  const den=sc(prodZ(J,sq(det)),K),vals=P.map(([vx,vy])=>add(prodZ(J,sq(diffZ(X,sc(prodZ(vx,det),K)))),sc(sq(diffZ(Y,sc(prodZ(J,det),vy))),K)));
  if(vals.some((p,i)=>word[i]===7?diffZ(p,vals[gs[1]]).length:diffZ(p,prodZ(old[word[i]],den)).length))return;
  if(vals.some(p=>!p.length))return;
  let fresh='';if(gs[1]>=0){fresh=canonical(vals[gs[1]],den);if(old.some(v=>canonical(v,[1n])===fresh))return;}
  const addr=canonical(X,det)+'|'+canonical(Y,det);locations.set(addr,fresh);
 }
 function visit(){if(word.length===6){inspect();return;}for(let i=0;i<8;i++){word.push(i);visit();word.pop();}}visit();
 const freq=new Map();for(const v of locations.values())freq.set(v,(freq.get(v)||0)+1);
 const base=freq.get('')||0;freq.delete('');return {ch,s,prime,old:old.map(q=>q.map(String)),raw,sites:locations.size,knownOnly:base,cap:base+Math.max(0,...freq.values())};
}
module.exports={charts,grade};if(require.main===module)for(const ch of charts())console.log(JSON.stringify(grade(ch)));
