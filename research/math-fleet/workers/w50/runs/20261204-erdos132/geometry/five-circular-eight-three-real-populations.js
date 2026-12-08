'use strict';
const {S,int,plus,minus,neg,times,frac,twice,over,radical}=require('./six-higher-model-nine-real-census.js');
const {zmul,zbar,square,divide,dist}=require('./six-higher-model-one-real-intervals.js');
const {coloring}=require('./five-high-models/real-hosts.js');
const sub=(a,b)=>a.map((t,i)=>minus(t,b[i])),scale=(a,s)=>a.map(t=>times(t,s)),div=(a,b)=>b[0]>0n?divide(a,b):b[1]<0n?neg(divide(a,neg(b))):null,dot=(a,b)=>plus(times(a[0],b[0]),times(a[1],b[1])),norm=a=>plus(square(a[0]),square(a[1]));
function core(P,Q){const pins=[P,zbar(P),Q,zbar(Q)],H=[dist(pins[0],pins[1]),dist(pins[2],pins[3]),dist(pins[0],pins[3]),dist(pins[0],pins[2])],dx=twice(twice(minus(Q[0],P[0]))),dy=twice(twice(P[1])),eq=twice(twice(Q[1]));
 const observer=(h,[a,b,c,d])=>{const x=div(minus(plus(h[a],h[b]),plus(h[c],h[d])),dx),y=div(minus(h[b],h[a]),dy);return x&&y?[x,y]:null;};
 function population(R,words=null,maxCandidates=Infinity){const H8=[...H,...pins.map(p=>dist(p,R))],pts=[],reflected=P=>[P[0],neg(P[1])],yp=[],yq=[];for(let a=0;a<8;a++)for(let b=0;b<8;b++)if(a!==b){const y=div(minus(H8[b],H8[a]),eq),x=div(minus(H8[b],H8[a]),dy);if(!x||!y)return null;yq.push([a,b,y]);if(a<b)yp.push([a,b,x]);}
 const accept=(p,inds,axis=0)=>{for(let i=0;i<4;i++)if(!over(dist(p,pins[i]),H8[inds[i]]))return;if(!H8.some(h=>over(h,dist(p,R))))return;pts.push({p,f:int(-1),axis});};
 const take=w=>{const p=observer(H8,w);if(!p)return false;const [a,b,c,d]=w;accept(p,w);accept(reflected(p),[b,a,d,c]);return true;};
 if(words){for(const w of words)if(!take(w))return null;}else for(const [a,b,y] of yp)for(const [c,d,z] of yq)if(over(y,z)&&!take([a,b,c,d]))return null;
 if(pts.length>maxCandidates)return null;const head=coloring(pts,H8,[]);if(head<8)return head+4;for(let a=0;a<8;a++)for(let b=0;b<8;b++)if(a!==b){const x=div(minus(H8[a],H8[b]),twice(minus(Q[0],P[0])));if(!x)return null;accept([x,int(0)],[a,a,b,b],1);}
 const center=H8.some(h=>over(h,int(1)))?1:0;return Math.min(head+4,coloring(pts,H8,[1])+center);}
 const edges=[[null,0,3,2],[0,null,2,3],[3,2,null,1],[2,3,1,null]];
 function fifths(X,w){const out=[];function line(D,B,known){if(known.length>=2)return true;const d=norm(D);if(d[0]<=0n)return false;
 if(known.length){const a=pins[known[0]],v=scale(D,divide(twice(dot(D,a)),d));out.push(sub(v,a));return true;}
 const s=radical(minus(d,square(B)));if(!s)return true;const perp=[neg(D[1]),D[0]];for(const sign of [s,neg(s)])out.push(scale(D,B).map((v,k)=>divide(plus(v,times(sign,perp[k])),d)));return true;}
 for(let i=0;i<4;i++){const known=w.map((d,j)=>d===i?j:-1).filter(j=>j>=0);if(!line(X,frac(minus(plus(norm(X),int(1)),H[i]),2n),known))return null;}
 for(let a=0;a<4;a++){const known=w.map((d,j)=>d===edges[a][j]?j:-1).filter(j=>j>=0);if(!line(sub(X,pins[a]),frac(minus(norm(X),int(1)),2n),known))return null;}return out;}
 return {pins,H,observer,population,fifths};}
module.exports={core};