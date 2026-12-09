'use strict';
const assert=require('node:assert/strict');
const pairs=n=>Array.from({length:n},(_,j)=>Array.from({length:j},(_,i)=>[i,j])).flat();
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function quadratic(h){
 const c=h===4?0:1;
 // Every centered pin and every defining equation is in Q[w], w²=cw−1.
 const F=(a,b=0,d=1)=>{assert([a,b,d].every(Number.isSafeInteger)&&d!==0);const g=gcd(gcd(a,b),d)*(d<0?-1:1);return [a/g,b/g,d/g];};
 const add=(A,B)=>F(A[0]*B[2]+B[0]*A[2],A[1]*B[2]+B[1]*A[2],A[2]*B[2]);
 const sub=(A,B)=>F(A[0]*B[2]-B[0]*A[2],A[1]*B[2]-B[1]*A[2],A[2]*B[2]);
 const mul=(A,B)=>F(A[0]*B[0]-A[1]*B[1],A[0]*B[1]+A[1]*B[0]+c*A[1]*B[1],A[2]*B[2]);
 const conj=A=>F(A[0]+c*A[1],-A[1],A[2]),zero=A=>!A[0]&&!A[1];
 const div=(a,b)=>{const t=mul(b,conj(b));return mul(mul(a,conj(b)),F(t[2],0,t[0]));};
 return {F,add,sub,mul,div,zero,specialize:(a,w,p,mod,inv)=>mod(mod(a[0]+w*a[1])*inv(a[2]))};
}
function grade(model,slots,raw,extra,pinOnly=false,trackConstants=false,opt={}){
 const p=raw.prime,w=raw.phase,h=extra?extra.h:(model===0?4:6),A=extra||quadratic(h);
 const {F,add,sub,mul,div,zero}=A;
 const Z=F(0),O=F(1),pow=[O];for(let i=1;i<h;i++)pow.push(mul(pow[i-1],F(0,1)));
 const P=opt.explicitPins||[[Z,Z],...slots.map(t=>[pow[t],pow[(h-t)%h]])],H=[],N=P.map(([a,b])=>mul(a,b));
 const keys=x=>JSON.stringify(x);
 for(const [i,j] of pairs(5)){const x=mul(sub(P[i][0],P[j][0]),sub(P[i][1],P[j][1]));if(!H.some(t=>zero(sub(t,x))))H.push(x);}
 assert.equal(H.length,opt.oldCount??3);
 const line=(i,j,t)=>{const a=sub(P[j][1],P[i][1]);return [div(sub(P[j][0],P[i][0]),a),div(add(sub(N[j],N[i]),t),a)];};
 const ax=new Map(),circles=[],fixed=P.slice();
 for(const [i,j] of pairs(5)){
  const l=line(i,j,Z),k=keys(l);if(!ax.has(k))ax.set(k,{l,pairs:[]});ax.get(k).pairs.push([i,j]);
  for(const d of H)for(const e of H)circles.push([i,d,...line(i,j,sub(d,e))]);
 }
 for(const {l} of ax.values())for(let i=0;i<5;i++)for(const r of H)circles.push([i,r,...l]);
 const axes=[...ax.values()];
 for(const [i,j] of pairs(axes.length)){
  const [b,c]=axes[i].l,[d,e]=axes[j].l;if(zero(sub(b,d)))continue;
  const y=div(sub(c,e),sub(b,d));fixed.push([sub(c,mul(b,y)),y]);
 }
 if(opt.coordinatePolynomials){
  const pol=new Map(),neg=a=>sub(Z,a),rec=a=>pol.set(keys(a),a);
  for(const q of fixed)for(const z of q)rec([neg(z),O]);
  for(const [i,r,b,c] of circles){
   const [u,v]=P[i],A=add(sub(c,mul(b,v)),u),f=sub(mul(u,sub(mul(b,v),c)),mul(b,r));
   rec([neg(f),neg(A),O]);
   rec([div(add(mul(sub(c,u),v),r),b),neg(div(add(sub(c,u),mul(b,v)),b)),O]);
  }
  return [...pol.values()];
 }
 const mod=t=>((t%p)+p)%p;
 const fpow=(t,n)=>{let s=1;for(t=mod(t);n;n=Math.floor(n/2)){if(n%2)s=mod(s*t);t=mod(t*t);}return s;};
 const inv=a=>{assert(mod(a));return fpow(a,p-2);},ev=a=>A.specialize(a,w,p,mod,inv);
 let nr=2;while(fpow(nr,(p-1)/2)!==p-1)nr++;
 const sqrt=new Map();
 if(opt.fastSquareRoot){
  const cache=new Map();
  function root(a){if(cache.has(a))return cache.get(a);if(!a)return 0;if(fpow(a,(p-1)/2)!==1)return null;
   let q=p-1,s=0;while(!(q%2)){s++;q/=2;}let cc=fpow(nr,q),x=fpow(a,(q+1)/2),t=fpow(a,q),m=s;
   while(t!==1){let i=1,u=mod(t*t);while(u!==1){u=mod(u*u);i++;}const b=fpow(cc,2**(m-i-1));x=mod(x*b);cc=mod(b*b);t=mod(t*cc);m=i;}
   x=Math.max(x,p-x);cache.set(a,x);return x;}
  sqrt.has=a=>root(a)!==null;sqrt.get=root;
 }else for(let a=0;a<p;a++)sqrt.set(mod(a*a),a);
 const kmul=(a,b)=>{const u=a%p,v=Math.floor(a/p),x=b%p,y=Math.floor(b/p);return mod(u*x+nr*v*y)+p*mod(u*y+v*x);};
 const ksub=(a,b)=>mod(a%p-b%p)+p*mod(Math.floor(a/p)-Math.floor(b/p));
 const roots=(a,f)=>{const disc=mod(a*a+4*f),u=mod(a*inv(2));if(!disc)return [u];
  if(sqrt.has(disc)){const v=mod(sqrt.get(disc)*inv(2));return [mod(u+v),mod(u-v)];}
  const v=mod(sqrt.get(mod(disc*inv(nr)))*inv(2));return [u+p*v,u+p*mod(-v)];
 };
 const loc=(g,t)=>{const [k,l,m,s]=g,[x,y]=t;return add(add(mul(k,mul(x,y)),mul(l,x)),add(mul(m,y),s));};
 const geom=[],index=new Map();
 function gr(g,cap){const d=g.find(a=>!zero(a));g=g.map(a=>div(a,d));const k=keys(g);
  if(!index.has(k)){index.set(k,geom.length);geom.push({g,cap:cap-P.filter(a=>zero(loc(g,a))).length,seats:new Set()});}
  return index.get(k);
 }
 for(const [i,j] of pairs(5)){const [x,y]=P[i],[u,v]=P[j];gr([Z,sub(v,y),sub(x,u),sub(mul(y,u),mul(x,v))],3);}
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++){
  const [x,y]=P[i],[u,v]=P[j],[s,t]=P[k],a=sub(u,x),b=sub(v,y),cc=sub(s,x),dd=sub(t,y);
  const d=sub(mul(a,dd),mul(b,cc));if(zero(d))continue;
  const H=sub(N[j],N[i]),L=sub(N[k],N[i]),l=div(sub(mul(H,dd),mul(L,b)),d),m=div(sub(mul(a,L),mul(cc,H)),d);
  gr([O,sub(Z,l),sub(Z,m),sub(add(mul(l,x),mul(m,y)),N[i])],4);
 }
 const weak=axes.filter(a=>a.pairs.length>=2).map(a=>gr([Z,O,a.l[0],sub(Z,a.l[1])],3));
 const paletteConstants=new Map();
 const addConstant=a=>{if(trackConstants)paletteConstants.set(keys(a),a);};
 const neg=a=>sub(Z,a);
 if(trackConstants)for(const t of fixed)for(const q of P){
  const n=mul(sub(t[0],q[0]),sub(t[1],q[1]));addConstant([neg(n),O]);
 }
 const sources=new Map(),pool=new Map(),skey=t=>t.join(',');
 const smush=t=>{pool.set(skey(t),t);return skey(t);};
 for(const T of fixed){const k=smush(T.map(ev));if(opt.captureOrder&&!sources.has(k))sources.set(k,{point:T});for(const {g,seats} of geom)if(zero(loc(g,T)))seats.add(k);}
 for(const [i,r,b,c] of circles){
  const [u,v]=P[i],B=ev(b),C=ev(c),A=add(sub(c,mul(b,v)),u),f=sub(mul(u,sub(mul(b,v),c)),mul(b,r));
  if(trackConstants)for(const [s,t] of P){
   const z=div(sub(u,s),b),U=add(add(r,mul(z,c)),sub(mul(s,t),mul(u,v))),V=sub(sub(v,t),z);
   if(zero(V))addConstant([neg(U),O]);
   else{
    const av=mul(A,V),c0=sub(add(mul(U,U),mul(av,U)),mul(f,mul(V,V)));
    addConstant([c0,neg(add(add(U,U),av)),O]);
   }
  }
  const lift=x=>[x,kmul(ksub(C,x),inv(B))];
  const seats0=roots(ev(A),ev(f)).map(x=>smush(lift(x)));
  if(opt.captureOrder)for(const key of seats0)if(!sources.has(key))sources.set(key,{line:[b,c],quadratic:[sub(Z,f),sub(Z,A),O]});
  for(const G of geom){
   const [k,l,m,s]=G.g,aa=sub(sub(add(mul(k,c),mul(l,b)),m),mul(k,A)),ff=sub(add(mul(m,c),mul(b,s)),mul(k,f));
   if(zero(aa)){if(zero(ff))for(const t of seats0)G.seats.add(t);}
   else{const x=div(sub(Z,ff),aa);if(zero(add(mul(x,sub(A,x)),f))){const k=skey(lift(ev(x)));assert(seats0.includes(k));G.seats.add(k);}}
  }
 }
 if(raw.fixedRecordCount!==undefined)assert.equal(pool.size,raw.fixedRecordCount);
 const pins=P.map(t=>t.map(ev)),old=new Set(H.map(ev)),Hkey=new Set(pins.map(skey));
 const dist=(a,b)=>kmul(ksub(a[0],b[0]),ksub(a[1],b[1]));
 const bank=[];for(const [k,q] of pool){if(Hkey.has(k))continue;let rays=new Set(pins.map(t=>dist(t,q)).filter(d=>!old.has(d)));
  if(rays.size<=3)bank.push({q,k,rays,gg:geom.flatMap((G,i)=>G.seats.has(k)?[i]:[])});
 }
 if(raw.eligibleFiniteSites!==undefined)assert.equal(bank.length,raw.eligibleFiniteSites);
 const edge=bank.map(({q},j)=>bank.slice(0,j).map(x=>dist(q,x.q))),cap=geom.map(g=>g.cap);
 function search(lim){
  let max=0,finite=0,visited=0;const crowded=[],target=lim===3?(opt.captureOrder??Infinity):Infinity;
  function rec(sel,tail,colors,caps){visited++;finite=Math.max(finite,5+sel.length);
   const free=lim===3?weak.reduce((s,g)=>s+caps[g],0):0,at=5+sel.length+free;max=Math.max(max,at);
   if(at>=target){const all=new Set(colors),edges=[];
    for(let k=0;k<sel.length&&all.size<=8-H.length;k++)for(let j=0;j<k&&all.size<=8-H.length;j++){
     const e=edge[sel[k]][sel[j]];if(!old.has(e)&&!all.has(e)){all.add(e);edges.push([bank[sel[k]].k,bank[sel[j]].k]);}}
    crowded.push({seats:sel.map(j=>bank[j].k),free,distinctPinFresh:colors.size,distinctJointFresh:all.size,edges});
   }
   for(let i=0;i<tail.length;i++){const j=tail[i],x=bank[j];
    if(5+sel.length+tail.length-i<=finite&&at+tail.length-i<=max&&at+tail.length-i<target)break;
    if(x.gg.some(z=>!caps[z]))continue;
    const col=new Set([...colors,...x.rays,...(pinOnly?[]:sel.map(z=>edge[j][z]).filter(a=>!old.has(a)))]);if(col.size>(opt.pinBudget??(pinOnly?1:8-H.length)))continue;
    const cc=caps.slice();x.gg.forEach(g=>cc[g]--);
    const next=tail.slice(i+1).filter(k=>new Set([...col,...bank[k].rays,...(pinOnly||old.has(edge[k][j])?[]:[edge[k][j]])]).size<=(opt.pinBudget??(pinOnly?1:8-H.length)));
    rec(sel.concat(j),next,col,cc);
   }
  }
  rec([],bank.flatMap((x,i)=>x.rays.size<=lim?[i]:[]),new Set(),cap);return {finite,maximum:max,visited,...(target<Infinity?{crowded,edgeSources:Object.fromEntries([...new Set(crowded.flatMap(r=>r.edges.flat()))].map(k=>[k,sources.get(k)]))}:{})};
 }
 return {model,p,phase:w,nonsquare:nr,groups:geom.length,weak,finiteBank:bank.length,...(opt.oldCount?{fixedRecordCount:pool.size}:{}),grades:{two:search(2),three:search(3)},...(trackConstants?{paletteConstants:[...paletteConstants.values()]}:{})};
}
module.exports={grade};
if(require.main===module){const fs=require('node:fs'),models=JSON.parse(fs.readFileSync('../center-four-rim/low-angular-models.json')),raw=JSON.parse(fs.readFileSync('fixed-bank-initial.json'));
 console.log(JSON.stringify([0,2,3,4].map(i=>grade(i,models[i].pins.map(p=>p[1]),raw[i]))));}
