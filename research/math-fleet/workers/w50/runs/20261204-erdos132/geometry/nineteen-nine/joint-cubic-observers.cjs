'use strict';
const {setup}=require('./complete-metric-gram.cjs'),{rawKernel}=require('./cubic-observer-extension.cjs');
const dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0n);
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const t=a%b;a=b;b=t;}return a;}
function normal(r){const g=r.reduce(gcd,0n);return g>1n?r.map(x=>x/g):r;}
function joint(core,candidates,target=3){
 const n=8,z=setup(n,core),K=rawKernel(z),k=K.length,unit=z.tri.map((_,i)=>K.map(v=>v[i])),pos=unit.slice(),identity=Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>i===j?1n:0n));
 for(const [a,b,c]of z.tri){const f=Array(k).fill(0n);for(let j=0;j<8;j++){const x=a-(j&1?1:0),y=b-(j&2?1:0),t=c-(j&4?1:0);if(!x||!y||!t)continue;const s=[0,3,5,6].includes(j)?1n:-1n,row=unit[z.keys[x][y][t]];for(let i=0;i<k;i++)f[i]+=s*row[i];}pos.push(f);}
 const N=n+target;let w='';for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)w+=j<n?z.pair[i][j]:1;
 const full=setup(N,w),M=full.pair,cache=new Map(),opts=[];
 for(let m=n;m<N;m++){const trip=[];for(let i=1;i<=m;i++)for(let j=i+1;j<=m;j++)for(let l=j+1;l<=m;l++)trip.push([i,j,l]);const rows=[];for(let i=0;i<trip.length;i++)for(let j=0;j<=i;j++)if(trip[i][2]===m||trip[j][2]===m)rows.push([trip[i],trip[j]]);opts[m]=rows;}
 function sufficientColors(m){for(let h=0;h<1<<(m+1);h++)if(h>>m&1){let a=0;for(let v=h;v;v&=v-1)a++;if(a!==8)continue;let mask=0;for(let i=0;i<=m;i++)if(h>>i&1)for(let t=0;t<i;t++)if(h>>t&1)mask|=1<<M[i][t];if(mask!==254)return false;}return true;}
 function impose(S,r){const d=S.map(v=>dot(v,r)),j=d.findIndex(x=>x!==0n);if(j<0)return S;if(S.length===1)return null;const T=S.filter((_,i)=>i!==j).map((v,h)=>{const i=h<j?h:h+1;if(!d[i])return v;const g=gcd(d[j],d[i]),a=d[j]/g,b=d[i]/g;return normal(v.map((x,l)=>a*x-b*S[j][l]));});return pos.some(f=>T.every(v=>!dot(v,f)))?null:T;}
 function advance(S,m){if(!sufficientColors(m))return null;for(const [U,V]of opts[m]){const c=full.minor(U,V),key=c.join(',');let r=cache.get(key);if(!r){r=Array(k).fill(0n);for(let j=0;j<c.length;j++)if(c[j]){const a=BigInt(c[j]);for(let l=0;l<k;l++)r[l]+=a*unit[j][l];}cache.set(key,r);}S=impose(S,r);if(!S)return null;}return S;}
 const counts=Array(target+1).fill(0),hits=[];
 function visit(S,idx,m,chosen,edge){if(m===N){hits.push([chosen,edge]);return;}for(let p=idx;p<candidates.length;p++){const str=candidates[p];for(let j=0;j<n;j++)M[m][j]=M[j][m]=+str[j];function links(j,u){if(j===m){const T=advance(S,m);if(T){counts[m-n+1]++;visit(T,p+1,m+1,[...chosen,p],[...edge,u]);}return;}for(let c=1;c<=6;c++){M[m][j]=M[j][m]=c;links(j+1,u+c);}}links(n,'');}}
 visit(identity,0,n,[],[]);return {counts,hits};}
module.exports={joint};