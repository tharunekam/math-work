"use strict";
function genericFourSpecialization(p,points){
 const mod=v=>(v%p+p)%p,pow=(v,e)=>{let r=1;for(;e;e=Math.floor(e/2),v=mod(v*v))if(e%2)r=mod(r*v);return r;};
 if(p%4!==3||Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))throw Error("need a prime congruent to three mod four");
 const code=(a,b)=>mod(a)+p*mod(b),re=x=>x%p,im=x=>Math.floor(x/p);
 const add=(x,y)=>code(re(x)+re(y),im(x)+im(y)),neg=x=>code(-re(x),-im(x)),sub=(x,y)=>add(x,neg(y));
 const mul=(x,y)=>code(re(x)*re(y)-im(x)*im(y),re(x)*im(y)+im(x)*re(y)),sc=(x,a)=>code(re(x)*a,im(x)*a);
 const P=points.map(pt=>pt.map(z=>mod(z))),sq=(x,y)=>add(mul(x,x),mul(y,y)),d2=(u,v)=>sq(sub(u[0],v[0]),sub(u[1],v[1]));
 const S=[],edges=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){edges.push([i,j]);S.push(d2(P[i],P[j]));}if(new Set([0,...S]).size!==7)throw Error("unclean palette");
 const inv=x=>{if(!x)throw Error("zero denominator");return pow(x,p-2);};
 function roots(t){if(!t)return[0];const r=pow(t,(p+1)/4);if(mod(r*r)===t)return[r,mod(-r)];
   const s=pow(mod(-t),(p+1)/4);if(mod(-s*s)!==t)throw Error("square root");return [code(0,s),code(0,-s)];}
 function axis(i,j,offset=0){
   const [x,y]=P[i],[z,t]=P[j];return [mod(2*(z-x)),mod(2*(t-y)),mod(z*z+t*t-x*x-y*y+offset)];
 }
 function lc(i,r,line){
   const [a,b,c]=line,[x,y]=P[i],den=mod(a*a+b*b),q=inv(den),shift=mod(c-a*x-b*y),h=mod(r*den-shift*shift);
   return roots(h).map(k=>[add(mod(x+mod(a*shift)*q),sc(k,mod(-b*q))),add(mod(y+mod(b*shift)*q),sc(k,mod(a*q)))]);
 }
 function ll(L,M){const [a,b,c]=L,[d,e,f]=M,q=inv(mod(a*e-b*d));return [[mod(mod(c*e-b*f)*q),mod(mod(a*f-c*d)*q)]];}
 const groups=new Map(),cores=[],defects=[],types={twoOld:0,oneOld:0,zeroOld:0};let descriptors=0,branches=0,tangent=0;
 function visit(type,tag,G){
   descriptors++;if(G.length===1&&type!=="zeroOld")tangent++;for(const Z of G){
     branches++;const D=P.map(Y=>d2(Z,Y)),isCore=P.findIndex(Y=>Y[0]===Z[0]&&Y[1]===Z[1]);
     if(isCore>=0){
       if(type!=="twoOld"||S[tag[2]]!==d2(P[isCore],P[tag[0]])||S[tag[3]]!==d2(P[isCore],P[tag[1]])||G.length!==2)throw Error("unresolved core degeneration");
       cores.push([tag,isCore]);continue;
     }
     const F=[...new Set(D.filter(x=>!S.includes(x)))].sort((a,b)=>a-b);
     if(!D.every(Boolean)||F.length<2){defects.push({type,tag,Z,D});continue;}
     if(F.length>2)continue;types[type]++;
     const key=F.join(",");if(!groups.has(key))groups.set(key,[]);groups.get(key).push({type,tag,Z});
   }
 }
 for(const [i,j] of edges)for(let a=0;a<6;a++)for(let b=0;b<6;b++)
   visit("twoOld",[i,j,a,b],lc(i,S[a],axis(i,j,S[a]-S[b])));
 for(let i=0;i<4;i++)for(let a=0;a<6;a++)for(const [j,k] of edges)if(i!==j&&i!==k)
   visit("oneOld",[i,a,j,k],lc(i,S[a],axis(j,k)));
 for(let t=0;t<edges.length;t++)for(let u=t+1;u<edges.length;u++){
   const [i,j]=edges[t],[k,l]=edges[u];visit("zeroOld",[i,j,k,l],ll(axis(i,j),axis(k,l)));
 }
 const histogram={};for(const L of groups.values())histogram[L.length]=(histogram[L.length]||0)+1;
 const max=Math.max(...Array.from(groups.values(),u=>u.length));return {p,points,S,descriptors,branches,tangent,coreBranches:cores.length,defects,types,groups:groups.size,histogram,max,largest:[...groups].filter(([k,v])=>v.length===max).slice(0,4)};
}
function twoStepCharts(p,settings){
 const mod=x=>(x%p+p)%p,inv=x=>{if(!x)throw Error("singular denominator");let e=p-2,v=x,r=1;for(;e;e=Math.floor(e/2),v=mod(v*v))if(e%2)r=mod(r*v);return r;};
 const sq=(u,v)=>mod((u[0]-v[0])**2+(u[1]-v[1])**2);
 const add=(u,v)=>[mod(u[0]+v[0]),mod(u[1]+v[1])],sub=(u,v)=>[mod(u[0]-v[0]),mod(u[1]-v[1])],scale=(c,u)=>[mod(c*u[0]),mod(c*u[1])];
 const J=u=>[mod(-u[1]),u[0]];
 function conditions(P){
   const edges=[],labels=new Set(),Y=[];for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
     edges.push([i,j]);const r=sq(P[i],P[j]);if(!labels.has(r)){labels.add(r);Y.push([i,j]);}}
   return [...edges.map(([i,j])=>({type:"bisector",i,j})),...P.flatMap((_,o)=>Y.map(([i,j])=>({type:"circle",o,i,j})))];
 }
 function append(P,rule,t){const a=P[rule.i],b=P[rule.j],v=sub(b,a);
   if(rule.type==="bisector")return add(scale(inv(2),add(a,b)),scale(t,J(v)));
   const den=inv(mod(1+t*t));return add(P[rule.o],add(scale(mod((1-t*t)*den),v),scale(mod(2*t*den),J(v))));
 }
 function palette(P){const set=new Set();for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)set.add(sq(P[i],P[j]));return [...set];}
 const [cx,cy,t,s]=settings,P=[[0,0],[1,0],[cx,cy]],base=conditions(P),rows=[];let degenerate=0;
 for(const a of base){const A=[...P,append(P,a,t)];if(palette(A).length!==5||palette(A).includes(0)){degenerate++;continue;}
   for(const b of conditions(A)){const B=[...A,append(A,b,s)],R=palette(B);if(R.length!==8||R.includes(0)){degenerate++;continue;}
     const candidates=[];for(const ra of R)for(const rb of R)for(const rc of R){
       const x=mod(mod(1+ra-rb)*inv(2)),y=mod(mod(sq(P[0],P[2])+ra-rc-mod(2*cx*x))*inv(mod(2*cy)));
       if(sq([x,y],P[0])!==ra||!B.every(V=>R.includes(sq([x,y],V))))continue;candidates.push([x,y]);
     }
     rows.push({a,b,candidates});
   }
 }
 const hist={};for(const q of rows)hist[q.candidates.length]=(hist[q.candidates.length]||0)+1;
 return {p,settings,charts:rows.length,degenerate,hist,max:Math.max(...rows.map(q=>q.candidates.length)),exceptional:rows.filter(q=>q.candidates.length)};
}
const assert=require("node:assert/strict");
const one=genericFourSpecialization(65519,[[0,0],[7,0],[12,31],[-13,19]]);
assert.equal(one.descriptors,303);assert.equal(one.tangent,0);assert.equal(one.coreBranches,12);assert.deepEqual(one.defects,[]);
assert.deepEqual(one.histogram,{"1":567,"3":4});
for(const [,V] of one.largest){
  assert(V.every(v=>v.type==="zeroOld"&&v.Z[0]===V[0].Z[0]&&v.Z[1]===V[0].Z[1]));
  assert.equal(new Set(V.flatMap(v=>v.tag)).size,3);
}
const two=twoStepCharts(65519,[12,31,17,41]);assert.equal(two.charts,312);assert.equal(two.degenerate,0);assert.equal(two.max,0);
console.log(JSON.stringify({one,two}));
