/* Decode a single six-spoke word of a parallel double progression, retaining
 exact affine incidence constraints and its remaining radial cubic. */
'use strict';
const aff=(a=0,x=0,y=0)=>[a,x,y];
const add=(p,q)=>p.map((v,i)=>v+q[i]),sc=(p,k)=>p.map(v=>v*k),sub=(p,q)=>add(p,sc(q,-1));
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const t=a%b;a=b;b=t;}return a;}
function prim(p){let g=p.reduce(gcd,0)||1;if((p.find(x=>x)||1)<0)g=-g;return p.map(x=>x/g);}
const mons=[];for(let d=0;d<=4;d++)for(let y=0;y<=d;y++)mons.push([d-y,y]);
const ix=(x,y)=>(x+y)*(x+y+1)/2+y;
function lift(p){return Array.from({length:15},(_,i)=>p[i]||0);}
function mul(p,q){const r=Array(15).fill(0);for(let i=0;i<p.length;i++)if(p[i])for(let j=0;j<q.length;j++)if(q[j]){
 const [x,y]=mons[i],[a,b]=mons[j];if(x+y+a+b>4)throw Error('degree overflow');r[ix(x+a,y+b)]+=p[i]*q[j];
 }return r;}
function pointOn(f,l){
 const [a,x,y]=l;for(let t=0;t<=3;t++){const d=y?y:x,X=y?t*d:-a-y*t,Y=y?-a-x*t:t*d;
 let v=0;for(let k=0;k<10;k++){const [i,j]=mons[k];v+=f[k]*X**i*Y**j*d**(3-i-j);}if(!Number.isSafeInteger(v))throw Error('inexact restriction');
 if(v)return false;}return true;
}

const {nztrim,primitiveZ,prodZ,diffZ}=require('../six-higher-model-nine-projection.js');
const {sq,sc:polyscale,add:polyadd}=require('./rectangular-vertical.js');
 const base=[aff(1),aff(4),...[-2,-1,0,1,2].map(k=>aff(k*k,2*k,1))],D=aff(0,1),H=aff(0,0,1),W=lift([0,0,1,-1]);

function decode(w){
  const r=w.map(i=>i===7?null:sc(base[i],2));let e=null;
  for(const [a,b,c] of [[0,1,2],[3,4,5]]){const h=(r[a]===null?1:0)+(r[c]===null?1:0)-(r[b]===null?2:0);
   if(!h){if(r[a]===null&&r[b]===null&&r[c]===null){return null;}continue;}
   const src=add(add(r[a]||aff(),r[c]||aff()),sc(r[b]||aff(),-2));e=sc(sub(aff(4),src),1/h);break;
  }
  if(w.includes(7)&&!e)throw Error('uncalibrated fresh row');
  for(let j=0;j<6;j++)if(r[j]===null)r[j]=e;
  const P=sub(r[0],r[2]),U=sub(r[1],r[4]),constraints=[
   sub(add(r[0],r[2]),add(aff(4),sc(r[1],2))),sub(add(r[3],r[5]),add(aff(4),sc(r[4],2))),
   sub(sub(P,sub(r[3],r[5])),sc(D,8))];

 const lines=new Map();for(const q of constraints){if(!q[1]&&!q[2]){if(q[0])return null;continue;}const v=prim(q);lines.set(v.join(),v);}
 const L=[...lines.values()];let xy=null;
 if(L.length>=2){const [a,x,y]=L[0],[b,u,v]=L[1],den=x*v-y*u;if(!den)return null;
  xy=prim([y*b-a*v,a*u-x*b,den]);if(xy[2]<0)xy=xy.map(n=>-n);
  if(L.some(([A,B,C])=>A*xy[2]+B*xy[0]+C*xy[1]))return null;
 }
 const T=add(lift(add(sc(H,4),sc(U,2))),sc(mul(D,P),-1)),phi=add(mul(W,sub(mul(P,P),sc(lift(r[1]),32))),mul(T,T));
 if(phi.slice(10).some(x=>x))throw Error('unexpected quartic');
 return {L,xy,P,T:T.slice(0,6),phi:phi.slice(0,10),fresh:e};
}
function plane(v,deg,x,y,z){let n=0n;for(let i=0;i<v.length;i++)if(v[i]){const [a,b]=mons[i];n+=BigInt(v[i])*x**BigInt(a)*y**BigInt(b)*z**BigInt(deg-a-b);}return n;}
function allowed(v){const [x,y,z]=v.map(BigInt),W=y*z-x*x;if(W<=0n)return false;
 const ls=[z,4n*z,...[-2n,-1n,0n,1n,2n].map(k=>y+k*k*z+2n*k*x)];return ls.every(q=>q>0n)&&new Set(ls.map(String)).size===7;
}
function lineParam(l){const [a,x,y]=l.map(BigInt);return y?{X:[0n,y],Y:nztrim([-a,-x]),Z:y}:{X:[-a],Y:[0n,x],Z:x};}
function restrict(v,deg,c){const {X,Y,Z}=c,pow=(P,n)=>n===0?[1n]:n===1?P:n===2?sq(P):prodZ(sq(P),P);let p=[];
 for(let i=0;i<v.length;i++)if(v[i]){const [a,b]=mons[i];p=polyadd(p,polyscale(prodZ(pow(X,a),pow(Y,b)),BigInt(v[i])*Z**BigInt(deg-a-b)));}return p;
}
function census(){
 const points=new Map(),lines=new Map(),curves=new Map(),w=[];
 function go(){if(w.length<6){for(let i=0;i<8;i++){w.push(i);go();w.pop();}return;}
  const s=decode(w);if(!s)return;const {P,T,fresh,phi,L,xy}=s;
  const record={w:w.join(''),P,T,fresh};
  if(xy){if(!allowed(xy))return;const [x,y,z]=xy.map(BigInt),q=plane(phi,3,x,y,z);if(q)return;
   const W=y*z-x*x,Y=plane(T,2,x,y,z);if(Y===0n||Y===8n*W)return;
   const X=plane(P,1,x,y,z);if(!points.has(xy.join()))points.set(xy.join(),{xy,raw:[]});points.get(xy.join()).raw.push(record);return;
  }
  if(L.length){const l=L[0],k=l.join(),r=primitiveZ(restrict(phi,3,lineParam(l)));if(r.length===1)return;
   if(!lines.has(k))lines.set(k,{l,rows:new Map()});const z=lines.get(k).rows,ky=r.join();if(!z.has(ky))z.set(ky,{p:r.map(String),raw:[]});z.get(ky).raw.push(record);return;
  }
  if(!phi.slice(1).some(x=>x)&&phi[0])return;
  const f=prim(phi),k=f.join();if(!curves.has(k))curves.set(k,{f,raw:[]});curves.get(k).raw.push(record);
 }
 go();const L=[...lines.values()].map(r=>({l:r.l,rows:[...r.rows.values()]}));return {points:[...points.values()],lines:L,curves:[...curves.values()]};
}
module.exports={decode,plane,allowed,lineParam,restrict,census};if(require.main===module)console.log(JSON.stringify(census()));
