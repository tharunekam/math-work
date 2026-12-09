'use strict';
const P=require('../../certificates/eight-core-nine/moving/polynomial.js');
function twoTurnHeptagons(P){
 const {gcd,quotient,mul,primitive}=P,cy=new Map([[1,[-1n,1n]]]);
 function cyclo(k){if(cy.has(k))return cy.get(k);let f=Array(k+1).fill(0n);f[0]=-1n;f[k]=1n;for(let d=1;d<k;d++)if(k%d===0)f=quotient(f,cyclo(d));cy.set(k,f);return f;}
 const out=[],fund=new Set(),mod=(i,n)=>(i%n+n)%n;
 for(let mask=1;mask<127;mask++){
  const w=Array.from({length:7},(_,j)=>mask>>j&1);if(w.reduce((a,b)=>a+b,0)>3)continue;
  const reps=[];for(let s=0;s<7;s++)for(const d of [-1,1])reps.push(w.map((_,j)=>w[mod(s+d*j,7)]).join(''));
  const word=reps.sort()[0];if(fund.has(word))continue;fund.add(word);
  const arr=word.split('').map(Number),m=arr.reduce((a,b)=>a+b,0),l=7-m,ex=[0];let e=0;
  for(const bit of arr){e+=bit?l:-m;ex.push(e);}if(ex.pop()!==0)throw Error('turn closure');let low=Math.min(...ex);const poly=Array(Math.max(...ex)-low+1).fill(0n);for(let a of ex)poly[a-low]++;
  let f=gcd(poly,[...poly].reverse()),orders=[],allowed=[];
  for(let k=1;k<=150&&f.length>1;k++){const u=cyclo(k);while(gcd(f,u).length===u.length){f=quotient(f,u);orders.push(k);}}
  if(f.length>1)throw Error('noncyclotomic reciprocal residual '+word+'/'+f);
  for(const k of new Set(orders))for(let a=0;a<k;a++){let h=a,j=k;while(j){[h,j]=[j,h%j]}if(h!==1)continue;
   const A=mod(k-2*l*a,2*k),B=mod(k+2*m*a,2*k);
   if(A&&B&&3*A<=k&&3*B<=k&&m*A+l*B===k&&A!==B)allowed.push([k,a,A,B]);
  }
  out.push({word,m,exponents:ex,orders,allowed});
 }
 return out;
}
const expected=require('./seven-endpoint-turn-pairs.json');
const result=twoTurnHeptagons(P);
if(JSON.stringify(result)!==JSON.stringify(expected)||result.some(r=>r.allowed.length))throw Error('turn classification mismatch');
console.log('PASS all',result.length,'binary heptagonal necklaces');
