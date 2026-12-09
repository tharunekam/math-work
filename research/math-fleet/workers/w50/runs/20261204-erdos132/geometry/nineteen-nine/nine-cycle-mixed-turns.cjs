'use strict';
const P=require('../../certificates/nine-core-nine/moving520/polynomial.js');
const {add,sub,mul,square,scale,gcd,primitive,one,S}=P;
function monomial(x,y,c=1n){return new Map([[x+','+y,c]]);}
function plus(a,b,sgn=1n){const r=new Map(a);for(const [k,v] of b){const z=(r.get(k)||0n)+sgn*v;if(z)r.set(k,z);else r.delete(k);}return r;}
const minus=(a,b)=>plus(a,b,-1n);
function times(a,b){let r=new Map();for(const [i,u] of a)for(const [j,v] of b){const [x,y]=i.split(',').map(Number),[z,w]=j.split(',').map(Number);r=plus(r,monomial(x+z,y+w,u*v));}return r;}
function bar(a){const r=new Map();for(const [i,v] of a){const [x,y]=i.split(',').map(Number);r.set((-x)+','+(-y),v);}return r;}
function shape(){// d=ab, c is the repeated third turn. a=d^4 c^2, b=d^-3 c^-2.
 const steps=[[0,0],[4,2],[1,0],[5,2],[2,0],[6,2],[3,0],[3,1],[3,2]];
 const vertices=Array(9);let pos=new Map();for(let i=0;i<9;i++){
  vertices[(4*i)%9]=pos;pos=plus(pos,monomial(...steps[i]));
 }const ds=[];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const q=minus(vertices[i],vertices[j]);ds.push(times(q,bar(q)));}return ds;
}
const R=[1n,1n,1n,1n],A=[0n,0n,0n,...R],B=[0n,0n,0n,1n],C=R;
function linearRemainder(f){
 if(!f.size)return [[],[]];
 const terms=[...f].map(([k,v])=>[...k.split(',').map(Number),v]),minX=Math.min(...terms.map(x=>x[0])),minY=Math.min(...terms.map(x=>x[1]));
 let c=[];for(const [x,y,v] of terms){const j=y-minY;c[j]=add(c[j]||[],[...Array(x-minX).fill(0n),v]);}
 c=Array.from({length:c.length},(_,i)=>c[i]||[]);
 for(let k=c.length-1;k>=2;k--){const h=c[k];if(h.length){for(let j=0;j<k;j++)c[j]=mul(A,c[j]);
   c[k-1]=sub(c[k-1],mul(B,h));c[k-2]=sub(c[k-2],mul(C,h));}c.pop();}
 return [c[0]||[],c[1]||[]];
}
function factors(word){
 const D=shape(),base=new Map(),linear=[];let g=[];
 for(let i=0;i<D.length;i++){const col=word[i];if(!base.has(col)){base.set(col,D[i]);continue;}
  const [v,u]=linearRemainder(minus(D[i],base.get(col)));if(!v.length&&!u.length)continue;
  const determinant=add(sub(mul(A,square(v)),mul(B,mul(v,u))),mul(C,square(u)));
  if(determinant.length)g=gcd(g,determinant);
  for(const [w,t] of linear){const cross=sub(mul(v,t),mul(w,u));if(cross.length)g=gcd(g,cross);}
  linear.push([v,u]);
 }
 if(!g.length)return {word,generic:true};while(g.length&&g[0]===0n)g.shift();
 return {word,gcd:primitive(g).map(String)};
}
module.exports={shape,factors,linearRemainder};
