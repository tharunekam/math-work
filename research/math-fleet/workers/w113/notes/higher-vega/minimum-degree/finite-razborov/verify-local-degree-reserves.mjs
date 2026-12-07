import {readFileSync} from 'node:fs';
import './verify-jin-eighteen.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const J=read('verified-jin.json').data,F=read('marked-families.json'),B=read('eighteen-gram.json').branches,R=read('local-degree-reserves.json');
const ck=(ok,msg)=>{if(!ok)throw Error(msg);};
const all=Array.from({length:2048},(_,i)=>i).filter(m=>J.edges.every(([a,b])=>!((m>>a&1)&&(m>>b&1))));
const H=[417,834,676,360,720],score=r=>J.wt.reduce((s,t,i)=>s+t*(r>>i&1),0);
ck(all.length===103&&all.filter(r=>score(r)===9).sort((a,b)=>a-b).join()===H.slice().sort((a,b)=>a-b).join(),'wrong hard masks');
const reserve=[];
for(let i=0;i<B.length;i++){
 const b=B[i],g=R[i];ck(b.name===g.name&&new Set(g.weights.map(z=>z[0])).size===g.weights.length,'invalid reserve index');
 ck(g.weights.every(([r,w])=>all.includes(r)&&(!H.includes(r)||b.allowed.includes(r))&&Number.isSafeInteger(w)&&w>0),'unavailable reserve');
 const den=g.weights.reduce((s,v)=>s+v[1],0),mass=p=>g.weights.reduce((s,[r,w])=>s+(p(r)?w:0),0),q=[10,14,16][i];
 ck(den===[29,41,47][i]&&den===g.den,'reserve mass');for(let j=0;j<11;j++)ck(mass(r=>r>>j&1)>=q,'weak reserve mark');
 ck(b.guards.reduce((s,h)=>s+mass(r=>!(r&h)),0)>=b.guards.length*q,'weak guard reserve');ck((q*53-18*den)*2491>=2*53*den,'reserve gap');
 reserve.push([q,den]);
}
const corrected=[];
for(const f of F.filter(x=>x.exhibited_bad_signatures.length>=4)){const X=f.exhibited_bad_signatures,k=X.length,max=f.max_incidence,den=f.mark_weights.reduce((s,x)=>s+x,0)+k*f.witness_weights;
 const inc=r=>f.mark_weights.reduce((s,w,i)=>s+w*(r>>i&1),0)+f.witness_weights*X.filter(z=>!(r&z)).length;
 ck(all.every(r=>inc(r)<=max)&&f.mark_weights.every(w=>Number.isSafeInteger(w)&&w>=0)&&Number.isSafeInteger(f.witness_weights)&&f.witness_weights>0,'incorrect dual');
 if(k===5){ck(X.length===5&&new Set(X).size===5&&X.every(r=>H.includes(r))&&3*max===den,'five hard masks');continue;}
 ck(den===265&&max===90&&265*18===90*53,'wrong four-mask dual');
 const drop=X.filter(r=>max-inc(r)>=15),keep=X.filter(r=>!drop.includes(r));
 ck(drop.length===2&&keep.length===2&&[1,4].includes(Math.abs(H.indexOf(keep[0])-H.indexOf(keep[1]))),'bad retained pair');
 for(const r of drop){const T=J.R.map((_,i)=>i).filter(i=>r>>i&1),subs=T.map(j=>r^(1<<j));ck(T.length===4&&subs.every(s=>all.includes(s)&&!H.includes(s)),'bad replacement class');
   for(const j of T)ck(subs.filter(m=>m>>j&1).length===3,'bad lost mark');}
 corrected.push({remove:drop,keep});
}
ck(corrected.length===5,'missing four-mask choice');
// The four-mask total variation multiplier is 53/3 + (1+53/12)*(1537/8).
ck(53n*32n+65n*1537n===101601n&&101601n*2n<2491n*96n,'four-case distance');
ck(18n*31137500n-53n===10574999n*53n&&3n*10574999n>31137500n,'wrong degree threshold');
ck(2491n*50000n===4n*31137500n&&999n+1n===50000n/50n,'slack is insufficient');
console.log(JSON.stringify({threshold:[10574999,31137500],localDegreeShortfall:[1,31137500],markedCap:[999,50000],slope:[2491,4],reserve,corrected}));
