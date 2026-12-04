"use strict";
const norm=p=>{while(p.length&&p[p.length-1]===0n)p.pop();return p};
function abs(x){return x<0n?-x:x}
function gcdI(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function add(a,b){return norm(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)))}
function scale(a,c){return norm(a.map(x=>x*c))}
function sub(a,b){return add(a,scale(b,-1n))}
function mul(a,b){if(!a.length||!b.length)return [];const p=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)p[i+j]+=a[i]*b[j];return norm(p)}
const sq=a=>mul(a,a),deriv=a=>norm(a.slice(1).map((v,j)=>v*BigInt(j+1)));
function primitive(a){if(a.length===0)return [];let c=a.reduce(gcdI,0n);if(a[a.length-1]<0n)c=-c;return a.map(x=>x/c)}
function rem(a,b){a=primitive(a);while(a.length>=b.length){const i=a.length-b.length,k=a[a.length-1],l=b[b.length-1];a=primitive(sub(scale(a,l),Array(i).fill(0n).concat(scale(b,k))))}return a}
function gcdP(a,b){a=primitive(a);b=primitive(b);while(b.length)[a,b]=[b,rem(a,b)];return primitive(a)}
function quot(a,b){const q=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(a.length>=b.length){let i=a.length-b.length,l=a[a.length-1],k=b[b.length-1];if(l%k)throw Error("nonintegral polynomial quotient");q[i]=l/k;a=sub(a,Array(i).fill(0n).concat(scale(b,q[i])))}if(a.length)throw Error("inexact polynomial quotient");return primitive(q)}
function oddFactors(f) {
  let p=primitive(f),g=gcdP(p,deriv(p)),w=quot(p,g),odd=[1n],factors=[];
  for(let i=1;w.length>1;i++){const y=gcdP(w,g),z=quot(w,y);if(z.length>1){factors.push({multiplicity:i,degree:z.length-1});if(i%2)odd=mul(odd,z)}w=y;g=quot(g,y)}
  return {factors,odd};
}
function signature(D0,divisors,vsg,wsg) {
  const D=BigInt(D0),d=4n*D,T=[0n,1n],t2=sq(T),M=[D,0n,1n],N=[-D,0n,1n],m2=sq(M);
  const fixed=divisors.map(x=>BigInt(x)),m=fixed.map(x=>x+D/x),n=fixed.map(x=>D/x-x);
  const E=[1n,0n,0n,0n,0n,0n];for(const x of m)for(let j=5;j>0;j--)E[j]+=x*x*E[j-1];
  const V=BigInt(vsg)*m.reduce((a,b)=>a*b,1n),W=BigInt(wsg)*n.reduce((a,b)=>a*b,1n);
  const H=scale(add(scale(t2,E[5]),scale(m2,E[4])),-1n),L=scale(mul(T,M),2n*V);
  const A=scale(L,d*d),h=scale(H,d*d);
  const U=sub(scale(mul(M,sub(sub(scale(N,W),scale(M,V)),scale(T,d*d*d))),2n*V),scale(H,d));
  const a2=sq(A),ut=mul(U,t2),g3=add(scale(mul(ut,A),2n),mul(add(scale(t2,E[1]),m2),a2));
  const g2=sub(add(mul(sq(U),t2),scale(mul(mul(h,A),t2),2n)),mul(add(scale(t2,E[2]),scale(m2,E[1])),a2));
  const g1=add(add(scale(mul(mul(M,a2),T),2n*V),scale(mul(ut,h),2n)),mul(add(scale(t2,E[3]),scale(m2,E[2])),a2));
  const dl=sub(sub(sub(sq(g2),scale(mul(g2,g3),2n*d)),scale(sq(g3),3n*d*d)),scale(mul(g1,g3),4n));
  const {factors,odd}=oddFactors(dl);
  return {D:D0,divisors,vsg,wsg,degree:dl.length-1,factors,oddDegree:odd.length-1,genus:Math.floor((odd.length-2)/2),odd:odd.map(String)};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(signature(60,[1,2,3,4,5],1,1),null,2));
