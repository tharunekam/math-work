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
let stats={cases:0,nonempty:0,weightedAssignmentVisits:0,exactFactorizationChecks:0,productCapChecks:0,conditionalBetterThanBothCapped:0,conditionalWorseThanBothCapped:0,conditionalBetterThanBothInteger:0,conditionalExact:0,productCapExact:0,priorityExact:0,independentExact:0},examples=[];
function orient(a,c,ms){
const R=a.filter(q=>q.c===c),B=a.filter(q=>q.c!==c),vs=[...new Set(a.flatMap(q=>q.k))],M=vs.length,id=new Map(vs.map((p,i)=>[p,i])),mask=k=>k.reduce((x,p)=>x|(1<<id.get(p)),0),rm=R.map(q=>mask(q.k)),bm=B.map(q=>mask(q.k));assert(M<=16,"size cap");for(const x of rm)for(const y of bm)assert(pop(x&y)<=1,"linearity");
const comp=vs.map((_,i)=>rm.filter(x=>x&(1<<i)).map(x=>x^(1<<i))),outside=bm.map(y=>rm.filter(x=>!(x&y)));
const pri=capped(B.map(b=>({...b,p:priority(R,b)})),ms),ind=capped(B.map(b=>({...b,p:b.k.reduce((p,v)=>p*(1-R.filter(a=>a.k.includes(v)).reduce((x,a)=>x*(1-1/a.k.length),1)),1)})),ms);
let exact=Infinity,cap=Infinity,bias=null;
for(const aa of [1,2,3]){let z=0,local=Array(M).fill(0),num=Array(B.length).fill(0),g=Array(B.length).fill(0);
for(let x=0;x<(1<<M);x++){const j=pop(x),weight=aa**j*(4-aa)**(M-j);stats.weightedAssignmentVisits++;
for(let i=0;i<M;i++)if(comp[i].every(y=>x&y))local[i]+=weight;
for(let i=0;i<B.length;i++)if(outside[i].every(y=>x&y))g[i]+=weight;
if(!rm.every(y=>x&y))continue;z+=weight;for(let i=0;i<B.length;i++)if((x&bm[i])===bm[i])num[i]+=weight}
assert(z>0,"positive normalizer");const alpha=local.map(l=>aa/(aa+(4-aa)*l/4**M)),probs=[],bounds=[];
for(let i=0;i<B.length;i++){const d=B[i].k.length;assert(num[i]*4**d===g[i]*aa**d,"exact numerator identity");stats.exactFactorizationChecks++;const p=num[i]/z,ub=B[i].k.reduce((x,v)=>x*alpha[id.get(v)],1);assert(p<=ub+1e-12,"Harris product cap");stats.productCapChecks++;probs.push({...B[i],p});bounds.push({...B[i],p:ub})}
const v=capped(probs,ms);if(v<exact){exact=v;bias=aa}cap=Math.min(cap,capped(bounds,ms));}
return{exact,cap,pri,ind,bias}}
let rng=271825;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*n)}function sample(n,k){const a=all(n);for(let i=0;i<k;i++){let j=i+rand(n-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)}
const full=(1<<n)-1;
for(let i=0;i<1000;i++){const es=sample(h,1+rand(4)),ws=sample(t,1+rand(4)),ends=[...es,...ws.map(w=>h+w)],z=full^ends.reduce((m,v)=>m|(1<<v),0),raw=clauses.filter(x=>!(x.mask&z)),a=peel(raw.filter(q=>!raw.some(r=>r.c===q.c&&r.k.length<q.k.length&&r.k.every(v=>q.k.includes(v))))),ms=masks(ends);stats.cases++;if(a.length)stats.nonempty++;const g=opt(a,ms);assert(g===opt(raw,ms),"reduction mismatch");const A=orient(a,0,ms),B=orient(a,1,ms),exact=Math.min(A.exact,B.exact),cap=Math.min(A.cap,B.cap),pri=Math.min(A.pri,B.pri),ind=Math.min(A.ind,B.ind);assert(g<=exact+1e-9&&exact<=cap+1e-9&&g<=pri+1e-9&&g<=ind+1e-9,"endpoint inequality");if(exact<Math.min(pri,ind)-1e-12)stats.conditionalBetterThanBothCapped++;if(exact>Math.max(pri,ind)+1e-12)stats.conditionalWorseThanBothCapped++;let fl=x=>Math.floor(x+1e-9);if(fl(exact)<Math.min(fl(pri),fl(ind))){stats.conditionalBetterThanBothInteger++;if(examples.length<5)examples.push({es,ws,g,exact,cap,pri,ind})}if(fl(exact)===g)stats.conditionalExact++;if(fl(cap)===g)stats.productCapExact++;if(fl(pri)===g)stats.priorityExact++;if(fl(ind)===g)stats.independentExact++;}
return {stats,examples}}
console.log(JSON.stringify(experiment(),null,2));
