'use strict';
function independent(cap,horizon,free,codes) {
 const patterns=[];for(let d=1;d<=cap;d++)for(let b=0;b<2**(d-1);b++){const p=[1,...Array.from({length:d-1},(_,i)=>(b>>i)&1?-1:1)];if(patterns.some(s=>p.length%s.length===0&&p.every((v,i)=>v===s[i%s.length])))continue;patterns.push(p)}
 const fixed=[2,3,4,5,6,7,8,9].filter(k=>k!==free),anchor=fixed[0],counts=Array(horizon+1).fill(0),s=Array(horizon+1).fill(0),b=Array(horizon+1).fill(0),c=Array(horizon+1).fill(0);s[0]=b[0]=c[0]=1;
 function extensions(q,d){if(d>horizon)return;function next(){let z=0;for(let j=0;j*free<=d;j++)z+=b[j]*q[d-j*free];c[d]=z;for(let j=1;j<d;j++)z+=s[j]*c[d-j];for(const t of [-1,1])if(Math.abs(z+t)<=1){s[d]=t;counts[d]++;extensions(q,d+1)}}if(d%free===0){for(const t of [1,-1]){b[d/free]=t;next()}}else next()}
 function factor(i,q){if(i===7){counts[0]++;extensions(q,1);return}const k=fixed[i];for(const j of (k===anchor?codes:patterns.map((_,i)=>i))){const p=patterns[j],next=q.slice();for(let t=1;t*k<=horizon;t++)for(let n=t*k;n<=horizon;n++)next[n]+=p[t%p.length]*q[n-t*k];factor(i+1,next)}}const row=Array(horizon+1).fill(0);row[0]=1;factor(0,row);return counts
}
module.exports={independent};
