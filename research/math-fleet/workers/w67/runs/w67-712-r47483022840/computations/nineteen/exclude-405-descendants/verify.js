'use strict';
const choose2=x=>x*(x-1)/2;
function rootHists(A,K){const h=Array(10).fill(0),out=[],special=[0,1,2,3,4,5,8,9];function rec(i,n,s,k){if(i===special.length){const b=A-s-6*(19-n),a=19-n-b;if(Math.min(a,b)<0)return;h[6]=a;h[7]=b;out.push([h.slice(),k]);return;}const d=special[i],q=choose2(d-6);for(let j=0;n+j<=19&&k+j*q<=K;j++){h[d]=j;rec(i+1,n+j,s+j*d,k+j*q);}h[d]=0;}rec(0,0,0,0);return out;}
function lower(E,A){const H0=969-E-285-6*(A-114),K=H0-E+536,out=Array.from({length:K+1},(_,k)=>({k,H19:H0-k,minH17:Infinity,classes:0,possible:0}));
 for(const [H,k] of rootHists(A,K)){let mx=-1;out[k].classes++;for(let u=0;u<=9;u++)for(let v=u;v<=9;v++){if(!H[u]||H[v]<=+(u===v))continue;const D=H.flatMap((x,i)=>Array(x-+(i===u)-+(i===v)).fill(i));if(D.some(d=>d>8))continue;let f=Array(97).fill(-1);f[0]=0;for(const d of D){const g=Array(97).fill(-1);for(let s=0;s<=96;s++)if(f[s]>=0)for(let j=Math.max(0,d-2);j<=Math.min(6,d,96-s);j++)g[s+j]=Math.max(g[s+j],f[s]+choose2(j));f=g;}mx=Math.max(mx,...f);}
 if(mx<0)continue;const h=275-mx;out[k].minH17=Math.min(h,out[k].minH17);if(h<=out[k].H19)out[k].possible++;}
 return {E,A,levels:out};}
const data=[[573,125],[573,126],[574,125]].map(x=>lower(...x));
if(data.some(z=>z.levels.some(t=>t.possible)))throw Error('unexcluded case');console.log(JSON.stringify(data,null,2));
