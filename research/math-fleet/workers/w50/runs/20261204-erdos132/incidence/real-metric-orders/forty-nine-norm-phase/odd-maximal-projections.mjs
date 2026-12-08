import {field7,fourProjection} from './nineteen-line-projections.mjs';
function oddMaximum(n,groups='all'){
 const F=field7(),V=Array.from({length:49},(_,i)=>i),H=[1,2,3,4,5,6],m=(n-1)/2,ns=Math.min(n,49-n),S=fourProjection(ns),delta=ns===n?0:196-8*n;
 const keys=new Set(),B=[0];function visit(){if(B.length===7){if(B.slice(1).reduce((s,x)=>s+x)!==m||B.filter(x=>x===1).length>3||B.filter(x=>x===4).length>1)return;
 keys.add(H.map(g=>[0,...H.map(h=>B[g*h%7])].join()).sort()[0]);return;}
 for(let j=1;j<=4;j++){B.push(j);visit();B.pop();}}visit();
 const axes=[1,3].map(h=>V.filter(x=>F.norm(x)===h)),dirs=H.map(h=>V.find(x=>F.norm(x)===h)),T=[];
 const W=[[100,62,-22,-90,-90,-22,62],[100,-22,-90,62,62,-90,-22],[100,-90,62,-22,-22,62,-90],
 [0,0,0,0,0,0,1],[0,0,0,0,0,1,1],[0,0,0,0,1,0,1],[0,0,0,1,0,0,1],[0,0,1,0,0,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,1,0,-1]];
 for(const w of W){const corr=H.concat(0).sort((a,b)=>a-b).map(k=>w.reduce((s,c,i)=>s+c*w[(i+k)%7],0)),sum=w.reduce((s,x)=>s+x),r=F.mod(n*sum),c=28*n*corr[0]-4*(n*n*sum*sum+r*(7-r));
 for(const us of axes)T.push({c,cs:dirs.map(z=>7*us.reduce((s,u)=>s+corr[F.dot(u,z)],0))});}
 const out=[];for(const key of keys){const b=key.split(',').map(Number);for(const d of H){if(b.includes(4)&&b[d]!==4)continue;
 const E=[0,...H.map(h=>(n+1)*b[h]-(h===d?n:0))],slack=n*(n-1)/2-E.reduce((s,x)=>s+x),upper=Math.min(4*n,4*ns-delta),lower=Math.max(0,-delta);
 if(E.some((e,i)=>i&&e>upper))continue;const tot=T.map(t=>t.c+t.cs.reduce((s,c,i)=>s+c*E[i+1],0)),abort=T.some((t,i)=>tot[i]+slack*Math.max(...t.cs)<0);
 const o={b,d,slack,pre:!abort,examined:0,positive:0,count:0},profiles=[];if(!abort&&groups!=='pre'){
 function gen(i,remaining){if(i===6){if(E[i]+remaining>upper||E[i]+remaining<lower)return;E[i]+=remaining;o.examined++;if(T.every(t=>t.c+t.cs.reduce((s,c,k)=>s+c*E[k+1],0)>=0)){
 o.positive++;const z=[0,...H.map(h=>E[h]+delta)];if(S.check(z).ok){o.count++;if(groups==='all')profiles.push(E.slice());}}E[i]-=remaining;return;}
 for(let j=Math.max(0,lower-E[i]);j<=Math.min(remaining,upper-E[i]);j++){E[i]+=j;gen(i+1,remaining-j);E[i]-=j;}}gen(1,slack);}
 if(profiles.length)o.profiles=profiles;out.push(o);}}
 return {n,ns,regimes:out};}
const rows=[];for(const n of [23,25,27,29,31,33,35,37,39]){
 const x=oddMaximum(n,'counts');rows.push({n:x.n,complement:x.ns,regimes:x.regimes.length,singleWave:x.regimes.filter(y=>!y.pre).length,examined:x.regimes.reduce((s,y)=>s+y.examined,0),positive:x.regimes.reduce((s,y)=>s+y.positive,0),survivors:x.regimes.filter(y=>y.count).map(y=>({b:y.b,d:y.d,count:y.count})),histograms:x.regimes.reduce((s,y)=>s+y.count,0)});
}
if(rows.map(r=>r.histograms).join()!=='0,929,11479,0,0,0,0,0,27818')throw Error('odd spectrum discrepancy');
console.log(JSON.stringify(rows,null,2));
