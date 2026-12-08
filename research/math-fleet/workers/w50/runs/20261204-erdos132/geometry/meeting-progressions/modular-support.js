'use strict';
const {add,sub,mul,sc}=require('../centered-square/full-seed.js'),P=101,inverse=Array(P).fill(0);
for(let a=1;a<P;a++)for(let b=1;b<P;b++)if(a*b%P===1){inverse[a]=b;break;}
function mod(p){const q=p.map(v=>Number((v%101n+101n)%101n));return q.length&&!q.at(-1)?null:q;}
function common(a,b){if(a===null||b===null||!a.length||!b.length)return true;let p=a,q=b;while(q.length>1){if(p.length<q.length){[p,q]=[q,p];continue;}p=p.slice();const d=inverse[q.at(-1)];while(p.length>=q.length){const k=p.length-q.length,m=p.at(-1)*d%P;for(let j=0;j<q.length;j++)p[k+j]=(p[k+j]-m*q[j]+P*P)%P;while(p.length&&!p.at(-1))p.pop();}if(!p.length)return true;[p,q]=[q,p];}return false;}
function necessary(f,ws){const groups=[];for(const [r,i,j]of ws){const X=sub(add(f.L[r],[f.D]),f.L[i]),Y=sub(add(f.L[r],f.T),f.L[j]),p=sub(f.metric(X,Y),sc(mul(f.L[r],f.H),4n*f.D));if(p.length===1)continue;groups.push([r,mod(p)]);}
 return support=>{const h=mod(support),count=Array(8).fill(0);let total=0;for(const [r,p]of groups)if(count[r]<f.cap[r]&&common(h,p)){count[r]++;if(++total===12)return true;}return false;};}
module.exports={necessary};
