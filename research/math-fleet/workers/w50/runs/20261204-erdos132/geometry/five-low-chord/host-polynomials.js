'use strict';
function lowChordPolynomials(E) {
 const {O,I,add,sub,mul,zero}=E;
 function trim(p){let n=p.length;while(n&&zero(p[n-1]))n--;return p.slice(0,n);}
 const plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||O,b[i]||O)));
 const minus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>sub(a[i]||O,b[i]||O)));
 const scale=(a,c)=>trim(a.map(v=>mul(v,c)));
 function times(a,b){if(!a.length||!b.length)return [];const s=Array(a.length+b.length-1).fill(O);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)s[i+j]=add(s[i+j],mul(a[i],b[j]));return trim(s);}
 const gcdInt=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r;}return a;};
 function normalize(p){p=trim(p);if(!p.length)return p;const a=p.at(-1);
  let adj;if(E.d===1)adj=I;else if(E.d===2)adj=[a[0]-(E.minimal?.[1]||0n)*a[1],-a[1]];else{
   const b=mul(a,[0n,1n,0n]),c=mul(a,[0n,0n,1n]);
   adj=[b[1]*c[2]-c[1]*b[2],c[1]*a[2]-a[1]*c[2],a[1]*b[2]-b[1]*a[2]];}
  const q=p.map(z=>mul(z,adj)),n=q.flat().reduce(gcdInt,0n)*(q.at(-1)[0]<0n?-1n:1n);
  if(!n||q.at(-1).slice(1).some(Boolean))throw Error('field normalization');
  return q.map(a=>a.map(c=>c/n));
 }
 function divide(a,b,needQuotient){let r=trim(a),q=[];if(!b.length)throw Error('polynomial zero divisor');
  while(r.length>=b.length){const j=r.length-b.length,x=r.at(-1),y=b.at(-1);if(needQuotient)q=plus(scale(q,y),[...Array(j).fill(O),x]);
   r=minus(scale(r,y),[...Array(j).fill(O),...scale(b,x)]);if(!needQuotient)r=normalize(r);}
  if(needQuotient&&r.length)throw Error('inexact polynomial quotient');
  return normalize(needQuotient?q:r);
 }
 function gcd(a,b){a=normalize(a);b=normalize(b);while(b.length){const r=divide(a,b,false);a=b;b=r;}return a;}
 const quot=(a,b)=>divide(a,b,true), derivative=a=>a.slice(1).map((v,i)=>mul(v,E.C(i+1)));
 return {trim,plus,minus,scale,times,normalize,gcd,quot,derivative};
}
module.exports={lowChordPolynomials};
