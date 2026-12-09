'use strict';
const {setup,verifiedKernel}=require('./complete-metric-gram.cjs');
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const t=a%b;a=b;b=t;}return a;}
function normal(a){const t=a.reduce(gcd,0n);return t>1n?a.map(x=>x/t):a;}
function combine(u,v,a,b){const g=gcd(a,b);a/=g;b/=g;return normal(u.map((x,i)=>a*x-b*v[i]));}
function rawKernel(z){const fast=verifiedKernel(z);if(fast)return fast.map(v=>v.map(BigInt));const m=z.tri.length,piv=Array(m);for(let t=0;t<z.oldTrip.length;t++)for(let u=0;u<=t;u++){let row=Array.from(z.minor(z.oldTrip[t],z.oldTrip[u]),BigInt);
 for(let i=0;i<m;i++)if(row[i]){if(piv[i])row=combine(row,piv[i],piv[i][i],row[i]);else{piv[i]=row;break;}}}
 const out=[];for(let l=0;l<m;l++)if(!piv[l]){let w=Array(m).fill(0n);w[l]=1n;for(let j=m-1;j>=0;j--)if(piv[j]){let sum=0n;for(let k=j+1;k<m;k++)sum+=piv[j][k]*w[k];if(sum){const g=gcd(piv[j][j],sum),a=piv[j][j]/g;w=w.map(v=>a*v);w[j]=-sum/g;}}out.push(normal(w));}return out;
}
const dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0n);
function test(n,word,limit=100000,permutation=null){
 if(permutation){const a=Array.from({length:n},()=>[]);let t=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)a[i][j]=a[j][i]=word[t++];word='';for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)word+=a[permutation[i]][permutation[j]];}
 const z=setup(n,word),K=rawKernel(z),k=K.length,m=z.tri.length,base=Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>i===j?1n:0n)),unit=z.tri.map((_,i)=>K.map(v=>v[i])),positive=unit.slice();
 for(const [a,b,c] of z.tri){const f=Array(k).fill(0n);for(let j=0;j<8;j++){const x=a-(j&1?1:0),y=b-(j&2?1:0),t=c-(j&4?1:0);if(!x||!y||!t)continue;const s=[0,3,5,6].includes(j)?1n:-1n,row=unit[z.keys[x][y][t]];for(let i=0;i<k;i++)f[i]+=s*row[i];}positive.push(f);}
 const projCache=new Map();
 function projected(U,V){const c=z.minor(U,V),key=c.join(',');if(projCache.has(key))return projCache.get(key);const row=Array(k).fill(0n);for(let j=0;j<m;j++)if(c[j]){const f=BigInt(c[j]);for(let i=0;i<k;i++)row[i]+=f*unit[j][i];}projCache.set(key,row);return row;}
 function impose(S,r){const t=S.map(w=>dot(w,r)),j=t.findIndex(x=>x!==0n);if(j<0)return S;return S.filter((_,i)=>i!==j).map((w,h)=>{const i=h<j?h:h+1;return t[i]?combine(w,S[j],t[j],t[i]):w;});}
 function impossible(S){return !S.length||positive.some(r=>S.every(w=>dot(r,w)===0n));}
 const opts=Array.from({length:n},()=>[]);const pairs=[];for(let i=1;i<n;i++)for(let j=1;j<i;j++)pairs.push([j,i]);
 for(let p=2;p<n;p++){const ps=pairs.filter(P=>P[1]<=p);for(let j=0;j<ps.length;j++)for(let i=0;i<=j;i++)if(ps[j].includes(p)||ps[i].includes(p))opts[p].push([[...ps[i],n],[...ps[j],n]]);
  for(let b=2;b<p;b++)for(let a=1;a<b;a++)for(const P of pairs)opts[p].push([[...P,n],[a,b,p]]);
 }
 let nodes=0,open=0;const candidates=[];function visit(p,S,s){if(p===n){candidates.push(s);return;}for(let l=1;l<z.K;l++){if(nodes>=limit){open++;continue;}nodes++;z.pair[p][n]=z.pair[n][p]=l;let T=S;for(const [U,V]of opts[p]){T=impose(T,projected(U,V));if(!T.length)break;}if(!impossible(T))visit(p+1,T,s+l);}}
 visit(0,base,'');return {nullity:k,nodes,open,candidates};
}
module.exports={test,rawKernel};