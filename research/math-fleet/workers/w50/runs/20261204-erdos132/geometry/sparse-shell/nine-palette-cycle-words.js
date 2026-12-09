'use strict';
function bracelets(n,c){const a=Array(n+1).fill(0),out=[];function visit(t,p){if(t>n){if(n%p)return;const s=a.slice(1).join(''),rev=[...s].reverse().join('');for(let j=0;j<n;j++)if(rev.slice(j)+rev.slice(0,j)<s)return;out.push(s);return;}a[t]=a[t-p];visit(t+1,p);for(let j=a[t-p]+1;j<c;j++){a[t]=j;visit(t+1,t);}}visit(1,1);return out;}
function heights(types){
 const keys=[...new Set(types.map(q=>q.join(',')))],v=keys.map(t=>t.split(',').map(Number)),lo=v.map(()=>1),hi=v.map(()=>3);
 for(let k=0;k<v.length;k++)for(let i=0;i<v.length;i++)for(let j=0;j<v.length;j++)if(i!==j&&v[i].every((a,b)=>a<=v[j][b])){lo[j]=Math.max(lo[j],lo[i]+1);hi[i]=Math.min(hi[i],hi[j]-1);}
 if(lo.some((x,j)=>x>hi[j]))return null;
 return {keys,lo,hi};
}
function candidates(n){
 const words=[],stats={};
 for(const s of bracelets(n,3)){const c=new Set(s).size;if(!s.includes('0')||c!==1+Math.max(...[...s].map(Number)))continue;
  const q=j=>Number(s[(j+n)%n]),T=[[],[]];for(let j=0;j<n;j++){const a=q(j),b=q(j+1),d=q(j+2);T[0].push([-Math.max(a,b),-Math.min(a,b)]);T[1].push([Math.min(a,d),-b,Math.max(a,d)]);}
  const h=T.map(heights);if(h.some(e=>!e))continue;words.push(s);const p=Array.from({length:n},(_,j)=>j+1).find(k=>n%k===0&&s.slice(k)+s.slice(0,k)===s);const key=c+'/'+p;stats[key]=(stats[key]||0)+1;
 }return {n,stats,words};
}
module.exports={bracelets,heights,candidates};
