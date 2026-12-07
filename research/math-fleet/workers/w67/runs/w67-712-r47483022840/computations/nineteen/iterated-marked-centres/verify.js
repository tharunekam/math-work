'use strict';
const fs=require('node:fs'),path=require('node:path'),P=JSON.parse(fs.readFileSync(path.join(__dirname,'duals.json'),'utf8'));
const ord=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,486,574],marked={};
function set(n,k,v){(marked[n]??={})[k]=v;}
[36,62,91,126,168,214,269,333,404,484].forEach((v,i)=>set(i+9,8,v));
[68,96,130,171,217,272,334,404,485].forEach((v,i)=>set(i+10,7,v));
[54,84,121,163,212,267,330,402,483].forEach((v,i)=>set(i+10,9,v));
set(17,10,399);set(18,10,481);set(19,10,572);
while(ord.length<24){const n=ord.length;ord.push(Math.floor(n*ord[n-1]/(n-3)));}
const slopes=[[1,0],[1,1],[2,1],[3,1],[4,1],[1,2],[2,3],[3,2],[1,-1],[2,-1],[3,-1],[1,3],[5,1]],checked=new Map;
function C(x){return x*(x-1)/2;}function J(x){return x*(x-1)*(x-2)/6;}
function col(o,r,m){return [J(o),C(o)*r,o*C(r),J(r),m*o*r,m*C(r)];}
function cap(n,k){let v=Math.min(ord[n],ord[n-1]+C(n-1)-C(k));for(let i=1;i<=k;i++)v=Math.min(v,marked[n]?.[i]??v);return v;}
for(const s of P.proof){const [a,b]=slopes[s.s],D=BigInt(s.den),L=Array(6).fill(0n);let rhs=0n;if(checked.has(s.id)||D<=0n)throw Error('proof indices');
 for(const [code,z] of s.dual){const [tag,o,r,m,id,index]=code,w=BigInt(z);if(w<0n)throw Error('weight');let A,B;
  if(tag==='unit'){if(!(Number.isInteger(o)&&o>=0&&o<6))throw Error('unit');A=Array(6).fill(0);A[o]=1;B=1;}
  else {const N=o+r+m,k=m?Math.max(o,m-1):0;if(o<0||o>s.K||r<0||r>s.n-1-s.K||m<0||N<4||N>21)throw Error('sample');A=col(o,r,m);const c=C(m)*o;
   if(tag==='base')B=(m?cap(N,k):ord[N])-c;
   else if(tag==='support'){const t=checked.get(id);if(!m||!t||t.n!==N||t.K>k||t.s!==index)throw Error('unsupported premise');const [h,j]=slopes[index],d=[0,0,0,0,o*r,C(r)];A=A.map((v,i)=>h*v+j*d[i]);B=t.val-h*c-j*(m-1)*o;}
   else throw Error('row type');}
  for(let i=0;i<6;i++)L[i]+=w*BigInt(A[i]);rhs+=w*BigInt(B);
 }
 const ar=col(s.K,s.n-1-s.K,1).map((v,i)=>BigInt(v*(a+(i>=4?b:0)))*D);
 if(!L.every((x,i)=>x>=ar[i])||rhs!==BigInt(s.rhs)||BigInt(s.val)!==rhs/D)throw Error('conclusion '+s.id);checked.set(s.id,s);
}
console.log(JSON.stringify({checked:checked.size,targets:P.targets.map(k=>{const s=checked.get(k);return [s.n,s.K,...slopes[s.s],s.val];})},null,2));
