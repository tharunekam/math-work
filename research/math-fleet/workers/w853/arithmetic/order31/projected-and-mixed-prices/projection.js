"use strict";
module.exports = (function projectionCore(){
const n=31,G=65536,ids=Array.from({length:30},(_,i)=>i+1);
const fact=k=>{let a=1n;for(let j=2;j<=k;j++)a*=BigInt(j);return a};
function safe(x){if(!Number.isSafeInteger(x))throw Error('unsafe exact integer');return x}
function project(b){
const y=[0,0,13356,21169,26712,31011,34525,37495,40068,42337,44367,46204,47880,49423,50851,52180,53424,54592,55693,56735,57723,58663,59560,60416,61236,62023,62779,63506,64207,64883,65536];
for(let k=2;k<=30;k++)if(y[k]<y[k-1])throw Error('grid order');
const s=Array(n).fill(0),c=Array(n).fill(0),cost=b.cost.map(row=>row.map(x=>safe(Number(x))));
for(const d of ids){s[d]=safe(cost[d][30]-cost[d][1]);c[d]=Math.min(...ids.map(k=>safe(safe(G*cost[d][k])-safe(s[d]*y[k]))));}
const order=ids.slice().sort((a,b)=>s[b]-s[a]||a-b);
return {base:safe(Number(b.base)),cost,s,c,y,order};}
function score(q,F,mask,K){let v=safe(G*q.base);for(const [d,k]of F)v=safe(v+safe(G*q.cost[d][k]));let j=0;for(const d of q.order)if(!(mask&(1<<(d-1))))v=safe(v+safe(q.c[d]+safe(q.s[d]*q.y[K[j++]])));if(j!==K.length)throw Error('incomplete rearrangement');return v;}
function state(F){const ds=new Set(),ks=new Set();let mask=0,e=0;for(const [d,k]of F){if(!ids.includes(d)||!ids.includes(k)||ds.has(d)||ks.has(k))throw Error('invalid fixed assignments');ds.add(d);ks.add(k);mask|=1<<(d-1);e+=(d-k)**2;}const R=ids.filter(d=>!ds.has(d)),K=ids.filter(k=>!ks.has(k));for(let i=0;i<R.length;i++)e+=(R[i]-K[i])**2;return{R,K,mask,e};}
function original(x,h){const w=x.st.get('energy-dual-check').prices(h.profile,h.weights);return project(w);}
function solve(x,F,initial,budget=400){
const newRefs=[],dynamic=[],seen=new Set(),leaves=[],open=[];let nodes=0,proposals=0;
function register(w){const k=w.profile.join(',');if(seen.has(k))return;seen.add(k);newRefs.push({profile:w.profile,weights:w.weights});dynamic.push(original(x,w));}
function visit(f){nodes++;const {R,K,mask,e}=state(f);
if(e>=176){leaves.push({f,e});return;}
for(let i=dynamic.length-1;i>=0;i--){const v=score(dynamic[i],f,mask,K);if(v>0){leaves.push({f,kind:'new',i,v});return;}}
for(let i=0;i<initial.length;i++){const v=score(initial[i],f,mask,K);if(v>0){leaves.push({f,kind:'bank',i,v});return;}}
if(proposals>=budget){open.push(f);return;}
const z=x.fit(x.fast,x.arb(x.fast),x.as,31,f,30,null);proposals++;const w=z.witness;if(!w)throw Error('missing fit witness');
if(z.receipt){x.arb(x.st).check(w);register(w);leaves.push({f,kind:'original',w});return;}
register(w);if(!R.length){open.push(f);return;}for(const k of K)visit([...f,[R[0],k]]);}
visit(F);return {F,nodes,proposals,closed:String(leaves.reduce((a,l)=>a+fact(30-l.f.length),0n)),pending:String(open.reduce((a,f)=>a+fact(30-f.length),0n)),newRefs,leaves,open};}
function audit(x,p,initial){
const big=BigInt,B=BigInt(G),dyn=p.newRefs.map(h=>original(x,h)),seen=new Set(),tested=new Set();let n=0n,pending=0n;
function checked(q){if(tested.has(q))return;tested.add(q);for(const d of ids)for(const k of ids)if(big(q.c[d])+big(q.s[d])*big(q.y[k])>B*big(q.cost[d][k]))throw Error('edge minorant');}
const entry=new Map();for(const l of [...p.leaves,...p.open.map(f=>({f,kind:'pending'}))]){const key=JSON.stringify(l.f);if(entry.has(key))throw Error('duplicate');entry.set(key,l);}
function visit(f){const key=JSON.stringify(f),l=entry.get(key),{R,K,e}=state(f);if(!l){if(!R.length)throw Error('gap');for(const k of K)visit([...f,[R[0],k]]);return;}
seen.add(key);const count=fact(R.length);
if(l.kind==='pending'){pending+=count;return;}n+=count;
if('e' in l){if(e!==l.e||e<176)throw Error('energy');return;}
if(l.kind==='original'){const w=l.w;const fixed=w.fixed||w.F||w.prefix;if(fixed&&JSON.stringify(fixed)!==JSON.stringify(f))throw Error('original fixed mismatch');x.arb(x.st).check(w);return;}
const q=(l.kind==='new'?dyn:initial)[l.i];checked(q);
let v=B*(big(q.base)+f.reduce((a,[d,k])=>a+big(q.cost[d][k]),0n));
const slopes=R.map(d=>big(q.s[d])).sort((a,b)=>a>b?-1:a<b?1:0),cols=K.map(k=>big(q.y[k])).sort((a,b)=>a>b?1:a<b?-1:0);
for(let i=0;i<R.length;i++)v+=big(q.c[R[i]])+slopes[i]*cols[i];
if(v!==big(l.v)||v<=0n)throw Error('integer score');}
visit(p.F);if(seen.size!==entry.size||n+pending!==fact(30-p.F.length)||String(n)!==p.closed||String(pending)!==p.pending)throw Error('partition');
return {F:p.F,nodes:p.nodes,proposals:p.proposals,strictLeaves:p.leaves.length,openLeaves:p.open.length,closed:String(n),pending:String(pending),verifiedMatrices:tested.size};}
return {project,original,score,state,solve,audit};})();
