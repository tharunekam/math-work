"use strict";
function audit(){
let seed=0x16301;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
function ok(x,msg){if(!x)throw Error(msg);}
function parity(n){let p=0;while(n){p^=1;n&=n-1;}return p;}
function spaces(m,d){let cur=[new Set([0])];for(let j=0;j<d;j++){let next=new Map();for(const H of cur)for(let x=1;x<1<<m;x++)if(!H.has(x)){let K=new Set([...H,...[...H].map(y=>y^x)]);let k=[...K].sort((a,b)=>a-b).join(",");next.set(k,K);}cur=[...next.values()];}return cur;}
function form(m){let rows=Array(m).fill(0);for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(rnd(2)){rows[i]^=1<<j;rows[j]^=1<<i;}return rows;}
function B(rows,x,y){let s=0;for(let i=0;i<rows.length;i++)if(x>>i&1)s^=parity(rows[i]&y);return s;}
let densityChecks=0,isotropicSpaces=0,cosetChecks=0,featureChecks=0,profileChecks=0,literalChecks=0,triangleChecks=0,distanceCases=0,symplecticIncidences=0;const maxNonconstant=[];
for(let m=3;m<=6;m++)for(let d=2;d<=Math.min(3,m);d++){
 const all=spaces(m,d),N=1<<m,q=1<<d;
 for(let r=0;r<=3;r++)for(let z=0;z<8;z++){
  const forms=Array.from({length:r},()=>form(m)),P=all.filter(H=>forms.every(b=>[...H].every(x=>[...H].every(y=>B(b,x,y)===0))));
  if(m>=(r+1)*(d-1)+2){ok(BigInt(P.length)*(1n<<BigInt(r*d*(d-1)/2+1))>=BigInt(all.length),"density");densityChecks++;}
  for(const H of P){isotropicSpaces++;const W=Array.from({length:N},(_,x)=>x).filter(s=>forms.every(b=>[...H].every(v=>B(b,s,v)===0)));ok(W.length*(2**(r*d))>=N,"orthogonal");ok(W.length%q===0,"cosets");
   const visited=new Set();for(const s of W)if(!visited.has(s)){cosetChecks++;for(const a of H){visited.add(s^a);for(const b of H){for(const f of forms){ok(B(f,s^a,s^b)===0,"feature");featureChecks++;}}}}
   ok(visited.size===W.length,"partition");
  }
  let w=Array.from({length:N},(_,v)=>v?rnd(N/2+1):0);let total=w.reduce((a,b)=>a+b,0);let mass=all.reduce((a,H)=>a+[...H].reduce((b,v)=>b+w[v],0),0);ok(mass*(N-1)===all.length*(q-1)*total,"incidence");profileChecks++;
 }
 if(m%2===0&&d<=m/2){const rows=Array.from({length:m},(_,i)=>1<<(i^1));const P=all.filter(H=>[...H].every(x=>[...H].every(y=>B(rows,x,y)===0)));const n=Array(N).fill(0);for(const H of P)for(const v of H)if(v)n[v]++;for(let v=1;v<N;v++){ok(n[v]*(N-1)===P.length*(q-1),"symplectic incidence");symplecticIncidences++;}}
}
for(let n=1;n<=5;n++)for(let z=0;z<240;z++){
 const clauses=Array.from({length:1+rnd(12)},()=>{let v=[];for(let i=0;i<n;i++){let t=rnd(3);if(t<2)v.push([i,t]);}return v;});
 let prev=null;
 for(let k=0;k<=n;k++){let count=0;for(let x=0;x<1<<(n+k);x++)if(!clauses.some(C=>C.every(([i,b])=>i<k?Boolean(x>>(2*i+b)&1):(x>>(k+i)&1)===b)))count++;
 if(prev!==null){ok(prev*2<=count,"literal domination");literalChecks++;}prev=count;}
}
for(let m of [2,4,6]){const N=1<<m,rows=Array.from({length:m},(_,i)=>1<<(i^1)),lines=spaces(m,2);let best=0;for(let z=0;z<40;z++){const a=Array.from({length:N},(_,i)=>i?rnd(2):0),g=(x,y)=>a[x^y]&B(rows,x,y);let non=0,dis=0;for(const H of lines){const [u,v]=[...H].filter(x=>x!==0);let count=0;for(let x=0;x<N;x++){const value=g(x,x^u)^g(x,x^v)^g(x^u,x^v),rhs=(a[u^v]&B(rows,u,v))^((a[u]^a[u^v])&B(rows,x,u))^((a[v]^a[u^v])&B(rows,x,v));ok(value===rhs,"triangle formula");count+=value;triangleChecks++;}
 const variable=!(a[u]===a[v]&&a[v]===a[u^v]);if(variable){non++;ok(count*2===N,"balanced line");}dis+=Math.min(count,N-count);}
 ok(dis*2>=non*N,"distance");best=Math.max(best,non);distanceCases++;
}ok(4*best>=3*lines.length,"example witness");maxNonconstant.push([m,best,lines.length]);}
return {densityChecks,isotropicSpaces,cosetChecks,featureChecks,profileChecks,literalChecks,triangleChecks,distanceCases,symplecticIncidences,maxNonconstant};
}
console.log(JSON.stringify(audit()));
