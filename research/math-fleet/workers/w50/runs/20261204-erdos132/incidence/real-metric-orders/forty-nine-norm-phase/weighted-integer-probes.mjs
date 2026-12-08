import {field7} from './nineteen-line-projections.mjs';
export function weightedWaves(n,diagonal,B,E){
 const F=field7(),V=Array.from({length:49},(_,i)=>i),H=[1,2,3,4,5,6],axes=[1,3].map(g=>V.filter(x=>F.norm(x)===g)),reps=H.map(h=>V.find(x=>F.norm(x)===h)),waves=Array.from({length:3**7},(_,k)=>Array.from({length:7},(_,i)=>Math.floor(k/3**i)%3-1));

 let best;for(const w of waves){const c=[0,1,2,3,4,5,6].map(h=>w.reduce((s,v,i)=>s+v*w[(i+h)%7],0)),W=w.reduce((a,b)=>a+b),r=F.mod(n*W);
 for(const us of axes){const cs=reps.map(v=>7*us.reduce((s,u)=>s+c[F.dot(u,v)],0)),base=28*diagonal*c[0]-4*(n*n*W*W+r*(7-r)),m=base+cs.reduce((s,x,i)=>s+x*E[i+1],0),cost=w.reduce((a,b)=>a+Math.abs(b),0);if(m<0&&(!best||best.cost>cost))best={w,g:F.norm(us[0]),base,cs,margin:m,cost};}}
 return best;}

