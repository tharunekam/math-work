'use strict';
// QPoint is recovered from its horizontal coordinate and squared height.
// Rational arithmetic and squared radicals give exact labels throughout.
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
function R(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]}
const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>R(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),sq=a=>mul(a,a),key=a=>a.join('/');
const old=[1,4,9].map(n=>R(n)),oldKeys=new Set(old.map(key)),pins=[0,1,2,3].map(n=>R(n));
function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function dist(p,q){
 const b=add(sq(sub(p.x,q.x)),add(p.h,q.h)),c=mul(R(4),mul(p.h,q.h)),n=isqrt(c[0]),d=isqrt(c[1]);
 const sign=-p.e*q.e;if(n*n===c[0]&&d*d===c[1])return key(add(b,R(BigInt(sign)*n,d)));
 return key(b)+(sign<0?'-':'+')+'sqrt('+key(c)+')';
}
function pool(){
 const points=new Map();
 function addPoint(x,h){if(h[0]<=0n||key(x)==='3/2')return;
   const v=pins.map(t=>key(add(sq(sub(x,t)),h))),extra=[...new Set(v.filter(s=>!oldKeys.has(s)))];if(extra.length>2)return;
   for(const e of [-1,1])points.set(key(x)+','+key(h)+','+e,{x,h,e,v,extra});}
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
   const a=pins[i],b=pins[j];for(const u of old)for(const v of old){
    const x=div(add(sub(sq(b),sq(a)),sub(u,v)),mul(R(2),sub(b,a)));addPoint(x,sub(u,sq(sub(x,a))));}
   const x=div(add(a,b),R(2));for(const t of pins)for(const u of old)addPoint(x,sub(u,sq(sub(x,t))));
 }
 return [...points.values()];
}
function census(){
 const bank=pool(),M=bank.map((p,i)=>bank.slice(0,i).map(q=>dist(p,q))),large=[],hist={};let best=0;
 function visit(S,start,K){best=Math.max(best,S.length);if(S.length>=9){large.push({S:S.slice(),colors:[...K]});hist[S.length]=(hist[S.length]||0)+1}
   for(let i=start;i<bank.length;i++){const col=new Set([...K,...bank[i].extra,...S.map(j=>M[i][j])]);if(col.size<=8)visit([...S,i],i+1,col);}
 }
 visit([],0,oldKeys);return {bank,M,large,best,hist};
}
module.exports={R,add,sub,mul,div,sq,key,old,oldKeys,pins,isqrt,dist,pool,census};
