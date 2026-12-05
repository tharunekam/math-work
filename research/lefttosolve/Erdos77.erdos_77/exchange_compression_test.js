function experiment(){
const E=[0,1,2,3,6,7,8,10,12,13,16],U=[4,5,9,11,14,15],T=[0,1,3,7,10,6],W=[2,4,5,8,9,11,12,13,14,15,16],h=E.length,t=W.length,n=h+t;
const sq=new Set([1,2,4,8,9,13,15,16]),red=(a,b)=>+sq.has((a-b+17)%17),assert=(b,m)=>{if(!b)throw Error(m)},all=x=>Array.from({length:x},(_,i)=>i);
const side=v=>v<h?0:v<n?1:2,endpointMask=v=>(1<<Math.floor(v/t))|(1<<(h+v%t));
function col(a,b){let s=side(a),r=side(b);if(s===0&&r===1)return null;if(s===0&&r===0)return red(E[a],E[b]);if(s===1&&r===1)return red(W[a-h],W[b-h]);if(s===0&&r===2)return red(E[a],U[b-n]);if(s===1&&r===2)return red(W[a-h],T[b-n]);return red(U[a-n],U[b-n])}
const uniq=new Map();
for(let a=0;a<n+U.length;a++)for(let b=a+1;b<n+U.length;b++)for(let c=b+1;c<n+U.length;c++)for(let d=c+1;d<n+U.length;d++){const A=[a,b,c,d],es=A.filter(v=>side(v)===0),ws=A.filter(v=>side(v)===1);if(!es.length||!ws.length)continue;const colors=new Set();for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const x=col(A[i],A[j]);if(x!==null)colors.add(x)}if(colors.size!==1)continue;const k=es.flatMap(e=>ws.map(w=>e*t+w-h)),color=[...colors][0],mask=k.reduce((m,v)=>m|endpointMask(v),0);uniq.set(color+":"+k.join(","),{k,c:color,mask})}
const clauses=[...uniq.values()];
function peel(a){let P=new Set(a.flatMap(x=>x.k));while(true){const live=a.filter(x=>x.k.every(v=>P.has(v))),A=[new Set(),new Set()];for(const x of live)for(const v of x.k)A[x.c].add(v);const Q=new Set([...P].filter(v=>A[0].has(v)&&A[1].has(v)));if(Q.size===P.size)return live;P=Q}}
function sat(a){function rec(x){while(true){let choice=-1,small=Infinity,changed=false;for(const {k,c} of a){if(k.some(v=>x[v]>=0&&x[v]!==c))continue;const free=k.filter(v=>x[v]<0);if(!free.length)return false;if(free.length===1){x[free[0]]=c^1;changed=true;break}if(free.length<small){choice=free[0];small=free.length}}if(changed)continue;if(choice<0)return true;const y=x.slice();x[choice]=0;y[choice]=1;return rec(x)||rec(y)}}return rec(Array(h*t).fill(-1))}
function pop(x){let a=0;while(x){a++;x&=x-1}return a}
function masks(ends){return all(1<<ends.length).map(z=>({cost:pop(z),mask:ends.reduce((m,v,i)=>m|((z>>i&1)?1<<v:0),0)}))}
function opt(a,ms){let best=Infinity;for(const {cost,mask} of ms)if(cost<best&&sat(a.filter(q=>!(q.mask&mask))))best=cost;return best}
function capped(a,ms){return Math.min(...ms.map(({cost,mask})=>cost+a.reduce((s,q)=>s+((q.mask&mask)?0:q.p),0)))}
function priority(R,B){const incident=B.k.map(p=>R.filter(a=>a.k.includes(p))),vs=[...new Set([...B.k,...incident.flatMap(f=>f.flatMap(a=>a.k))])],id=new Map(vs.map((p,i)=>[p,i])),M=vs.length;assert(M<=16,"priority size");const mask=a=>a.reduce((x,p)=>x|(1<<id.get(p)),0),bm=mask(B.k),rest=new Map(B.k.map((p,i)=>[id.get(p),incident[i].map(a=>mask(a.k.filter(v=>v!==p)))]));let dp=new Float64Array(1<<M);dp[0]=1;for(let P=0;P<dp.length;P++)if(dp[P])for(let j=0;j<M;j++)if(!(P&(1<<j))&&(!(bm&(1<<j))||rest.get(j).some(a=>!(a&P))))dp[P|(1<<j)]+=dp[P];let f=1;for(let j=2;j<=M;j++)f*=j;return dp.at(-1)/f}

let stats={cases:0,nonempty:0,orientations:0,blueEvents:0,strictlyCompressible:0,noncompressibleNotTight:0,minimumRedHittingSets:0,outsideTransversalVisits:0,uniformExchangeExact:0,uniformTightExact:0,exchangeBetterThanBothCapped:0,exchangeBetterThanBothInteger:0,tightBetterThanExchange:0},examples=[];
function orient(a,c,ms){
const R=a.filter(q=>q.c===c),B=a.filter(q=>q.c!==c),vs=[...new Set(a.flatMap(q=>q.k))],M=vs.length,id=new Map(vs.map((p,i)=>[p,i])),mask=k=>k.reduce((x,p)=>x|(1<<id.get(p)),0),rm=R.map(q=>mask(q.k)),bm=B.map(q=>mask(q.k)),full=(1<<M)-1;
assert(M<=16,"size cap");for(const x of rm)for(const y of bm)assert(pop(x&y)<=1,"linearity");
let min=Infinity,mins=[];for(let x=0;x<=full;x++){if(pop(x)>min||!rm.every(y=>x&y))continue;if(pop(x)<min){min=pop(x);mins=[]}mins.push(x)}
stats.minimumRedHittingSets+=mins.length;stats.orientations++;
const uncompressed=[],tight=[];
for(let i=0;i<B.length;i++){
const bb=bm[i],outside=full^bb,ps=B[i].k.map(v=>id.get(v)),comp=ps.map(j=>rm.filter(x=>x&(1<<j)).map(x=>x&outside));let delta=0;
for(let T=outside;;T=(T-1)&outside){stats.outsideTransversalVisits++;const eligible=comp.filter(f=>f.every(x=>T&x)).length;delta=Math.max(delta,eligible-pop(T));if(T===0)break}
const present=mins.some(x=>(x&bb)===bb);stats.blueEvents++;
if(delta>0){stats.strictlyCompressible++;assert(!present,"strict exchange certificate violated");}else{uncompressed.push(B[i]);if(!present)stats.noncompressibleNotTight++;}
if(present)tight.push(B[i]);}
const cover=q=>Math.min(...ms.filter(s=>q.every(x=>s.mask&x.mask)).map(s=>s.cost));
const e=cover(uncompressed),k=cover(tight),pri=capped(B.map(b=>({...b,p:priority(R,b)})),ms),ind=capped(B.map(b=>({...b,p:b.k.reduce((p,v)=>p*(1-R.filter(a=>a.k.includes(v)).reduce((x,a)=>x*(1-1/a.k.length),1)),1)})),ms);
assert(k<=e,"tight support subset");return{e,k,pri,ind}}
let rng=271825;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*n)}function sample(n,k){const a=all(n);for(let i=0;i<k;i++){let j=i+rand(n-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)}
const full=(1<<n)-1;
for(let i=0;i<1000;i++){const es=sample(h,1+rand(4)),ws=sample(t,1+rand(4)),ends=[...es,...ws.map(w=>h+w)],z=full^ends.reduce((m,v)=>m|(1<<v),0),raw=clauses.filter(x=>!(x.mask&z)),a=peel(raw.filter(q=>!raw.some(r=>r.c===q.c&&r.k.length<q.k.length&&r.k.every(v=>q.k.includes(v))))),ms=masks(ends);stats.cases++;if(a.length)stats.nonempty++;const g=opt(a,ms);assert(g===opt(raw,ms),"reduction mismatch");const A=orient(a,0,ms),B=orient(a,1,ms),e=Math.min(A.e,B.e),k=Math.min(A.k,B.k),pri=Math.min(A.pri,B.pri),ind=Math.min(A.ind,B.ind);assert(g<=k&&k<=e,"endpoint gate");if(e===g)stats.uniformExchangeExact++;if(k===g)stats.uniformTightExact++;if(k<e)stats.tightBetterThanExchange++;if(e<Math.min(pri,ind)-1e-12)stats.exchangeBetterThanBothCapped++;if(e<Math.min(Math.floor(pri+1e-9),Math.floor(ind+1e-9))){stats.exchangeBetterThanBothInteger++;if(examples.length<5)examples.push({es,ws,g,e,k,pri,ind})}}
return {stats,examples}}
console.log(JSON.stringify(experiment(),null,2));
