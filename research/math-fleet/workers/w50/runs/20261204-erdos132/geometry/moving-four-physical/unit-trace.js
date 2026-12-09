'use strict';
const abs=a=>a<0n?-a:a, gcd=(a,b)=>b?gcd(b,a%b):abs(a);
function trim(a){while(a.length&&a.at(-1)===0n)a.pop();return a;}
function simple(a){const d=a.reduce(gcd,0n);return d?a.map(v=>v/d):[];}
function add(a,b,c=1n){const y=a.slice();for(let j=0;j<b.length;j++)y[j]=(y[j]||0n)+c*b[j];return trim(y);}
function variation(seq,x){const sign=q=>q<0n?-1:q>0n?1:0;const v=seq.map(f=>sign(f.reduceRight((y,z)=>x*y+z,0n))).filter(Boolean);return v.slice(1).filter((s,i)=>s!==v[i]).length;}
function realTrace(h){
 const f=h.map(BigInt),n=f.length-1;if(n===1)return {possible:abs(f[0])===abs(f[1]),linear:true};
 if(n%2||!f.every((v,i)=>v===f[n-i]))return {possible:false,reciprocal:false};
 const d=n/2;let a=[2n],b=[0n,1n],u=[f[d]];
 for(let j=1;j<=d;j++){u=add(u,b,f[d+j]);[a,b]=[b,add([0n,...b],a,-1n)];}
 const z=[simple(u),simple(u.slice(1).map((q,i)=>q*BigInt(i+1)))];
 while(z.at(-1).length){let A=z.at(-2).slice(),B=z.at(-1),c=B.at(-1),k=c<0n?-1n:1n;
  while(A.length>=B.length){let e=A.at(-1)*k,l=A.length-B.length;A=simple(add(A.map(t=>t*abs(c)),[...Array(l).fill(0n),...B],-e));}
  if(!A.length)break;z.push(A.map(q=>-q));}
 const lo=variation(z,-2n),hi=variation(z,2n),end=[-2n,2n].some(x=>u.reduceRight((v,c)=>x*v+c,0n)===0n);
 return {possible:lo>hi||end,tracePolynomial:u.map(String),variations:[lo,hi],endpoint:end};
}
module.exports={realTrace};
