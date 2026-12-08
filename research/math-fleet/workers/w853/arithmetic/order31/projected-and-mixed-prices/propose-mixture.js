"use strict";
module.exports = function mixedDiscovery(mix,n,F,B,cap=175,rounds=64){
const ids=Array.from({length:n-1},(_,i)=>i+1),fixedR=new Set(F.map(z=>z[0])),fixedK=new Set(F.map(z=>z[1])),R=ids.filter(i=>!fixedR.has(i)),K=ids.filter(i=>!fixedK.has(i)),m=B.length,tol=1e-8;
function scores(f){return B.map(b=>(Number(b.base)+f.reduce((s,[d,k])=>s+Number(b.cost[d][k]),0))/1e8);}
const energy=f=>f.reduce((s,[d,k])=>s+(d-k)**2,0);
function lp(rows){
 const nv=m+2,nc=rows.length+2,total=nv+nc,RR=Array.from({length:nc+1},()=>new Float64Array(total+1)),bas=[];
 for(let i=0;i<rows.length;i++){const[a,e]=rows[i];for(let j=0;j<m;j++)RR[i][j]=-a[j]-25;RR[i][m]=-e;RR[i][m+1]=1;}
 for(let j=0;j<m;j++)RR[rows.length][j]=1;RR[rows.length][total]=1;RR[rows.length+1][m]=1;RR[rows.length+1][total]=1;
 for(let i=0;i<nc;i++){RR[i][nv+i]=1;bas[i]=nv+i;}RR[nc][m+1]=-1;
 for(let it=0;it<5000;it++){let q=-1;for(let j=0;j<total;j++)if(RR[nc][j]<-tol){q=j;break;}if(q<0){const x=new Float64Array(nv);for(let i=0;i<nc;i++)if(bas[i]<nv)x[bas[i]]=RR[i][total];return x;}
 let p=-1,ratio=Infinity;for(let i=0;i<nc;i++)if(RR[i][q]>tol){const z=RR[i][total]/RR[i][q];if(z<ratio-tol||Math.abs(z-ratio)<=tol&&(p<0||bas[i]<bas[p])){p=i;ratio=z;}}
 if(p<0)throw Error('unbounded proposal LP');const rr=RR[p],v=rr[q];for(let j=0;j<=total;j++)rr[j]/=v;
 for(let i=0;i<=nc;i++)if(i!==p){const s=RR[i][q];if(Math.abs(s)>1e-13)for(let j=0;j<=total;j++)RR[i][j]-=s*rr[j];}bas[p]=q;}
 throw Error('discovery LP pivot cap');}
const candidates=[],seen=new Set();let best=null;
function record(f){const key=f.map(z=>z[1]).join(',');if(seen.has(key))return false;seen.add(key);candidates.push([scores(f),(energy(f)-cap)/10]);return true;}
record([...F,...R.map((d,i)=>[d,K[i]])]);for(let it=0;it<rounds;it++){
 const x=lp(candidates),w=Array.from(x.slice(0,m)).map(v=>Math.max(0,Math.round(v*10000))),sum=w.reduce((s,v)=>s+v,0);if(!sum)break;
 const mu=Math.round(Math.max(0,x[m])*1e7*sum),rc=mix.bound(n,F,B,w,mu,cap),val=Number(rc.minimum)/sum;
 if(!best||val>best.val)best={val,w,mu,receipt:rc,iterations:it+1};
 if(!record([...F,...rc.permutation]))break;}
return best;};
