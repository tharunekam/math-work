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


let stats={cases:0,nonempty:0,weightProfiles:0,weightedExactExchange:0,weightedExactTight:0,uniformExactExchange:0,uniformExactTight:0,weightedStrictImprovementExchange:0,weightedStrictImprovementTight:0,weightedBeatBothPriorInteger:0,twoLevelExactChecks:0,minimumWeightAssignments:0},examples=[];
function orient(a,c,ms){
const R=a.filter(q=>q.c===c),B=a.filter(q=>q.c!==c),vs=[...new Set(a.flatMap(q=>q.k))],M=vs.length,id=new Map(vs.map((p,i)=>[p,i])),mask=k=>k.reduce((x,p)=>x|(1<<id.get(p)),0),rm=R.map(q=>mask(q.k)),bm=B.map(q=>mask(q.k)),full=(1<<M)-1;
assert(M<=16,"size cap");for(const x of rm)for(const y of bm)assert(pop(x&y)<=1,"linearity");
const blue=vs.map(v=>B.filter(q=>q.k.includes(v)).reduce((s,q)=>s+16/2**q.k.length,0)),redload=vs.map(v=>R.filter(q=>q.k.includes(v)).reduce((s,q)=>s+16/2**q.k.length,0));
const endpointLoad=vs.map(v=>vs.reduce((s,u,i)=>s+((endpointMask(v)&endpointMask(u))?blue[i]:0),0));
const profiles=[vs.map(()=>1),blue.map(x=>1+x),blue.map((x,i)=>1+Math.floor(32*x/(1+redload[i]))),blue.map((x,i)=>1+x+endpointLoad[i]),blue.map((x,i)=>1+Math.floor(32*x/(1+endpointLoad[i])))];
const comps=B.map((q,i)=>q.k.map(v=>({bit:1<<id.get(v),cs:rm.filter(x=>x&(1<<id.get(v))).map(x=>x&~bm[i])})));
const cover=q=>Math.min(...ms.filter(s=>q.every(x=>s.mask&x.mask)).map(s=>s.cost));
function costs(w){let cs=new Float64Array(1<<M);for(let x=1;x<=full;x++){const bit=x&-x;cs[x]=cs[x^bit]+w[31-Math.clz32(bit)]}return cs}
function analyze(w){stats.weightProfiles++;const cs=costs(w);let best=Infinity,mins=[];for(let x=0;x<=full;x++){if(cs[x]>best||!rm.every(y=>x&y))continue;if(cs[x]<best){best=cs[x];mins=[]}mins.push(x)}stats.minimumWeightAssignments+=mins.length;
let E=[],K=[];for(let i=0;i<B.length;i++){const bb=bm[i],outside=full^bb;let compress=false;for(let T=outside;;T=(T-1)&outside){let eligible=0;for(const x of comps[i])if(x.cs.every(y=>T&y))eligible|=x.bit;if(cs[eligible]>cs[T]){compress=true;break}if(T===0)break}
const tight=mins.some(x=>(x&bb)===bb);assert(!compress||!tight,"weighted exchange");if(!compress)E.push(B[i]);if(tight)K.push(B[i]);}return{e:cover(E),k:cover(K)}}
const rs=profiles.map(analyze),u=rs[0],e=Math.min(...rs.map(x=>x.e)),k=Math.min(...rs.map(x=>x.k));
const pri=capped(B.map(b=>({...b,p:priority(R,b)})),ms),ind=capped(B.map(b=>({...b,p:b.k.reduce((p,v)=>p*(1-R.filter(a=>a.k.includes(v)).reduce((x,a)=>x*(1-1/a.k.length),1)),1)})),ms);
// Construct an optimal endpoint cover and a red-hitting paint in its residual.
// The exact two-level profile must recover that cost using only strict exchange.
const z=ms.slice().sort((x,y)=>x.cost-y.cost).find(s=>sat(a.filter(q=>!(q.mask&s.mask))));
const r0=R.filter(q=>!(q.mask&z.mask)).map(q=>mask(q.k)),b0=B.filter(q=>!(q.mask&z.mask)).map(q=>mask(q.k));
let H=-1;const removed=vs.reduce((m,v,i)=>m|((endpointMask(v)&z.mask)?1<<i:0),0);
for(let x=0;x<=full;x++)if((x&removed)===removed&&r0.every(y=>x&y)&&b0.every(y=>(x&y)!==y)){H=x;break}
assert(H>=0&&rm.every(y=>H&y),"extended paint");const profile=vs.map((_,i)=>(H&(1<<i))?1:M+1),exact=analyze(profile);assert(exact.e===z.cost&&exact.k===z.cost,"two-level equality");stats.twoLevelExactChecks++;
return{e,k,ue:u.e,uk:u.k,pri,ind}}
let rng=271825;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*n)}function sample(n,k){const a=all(n);for(let i=0;i<k;i++){let j=i+rand(n-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)}
const full=(1<<n)-1;
for(let i=0;i<1000;i++){const es=sample(h,1+rand(4)),ws=sample(t,1+rand(4)),ends=[...es,...ws.map(w=>h+w)],z=full^ends.reduce((m,v)=>m|(1<<v),0),raw=clauses.filter(x=>!(x.mask&z)),a=peel(raw.filter(q=>!raw.some(r=>r.c===q.c&&r.k.length<q.k.length&&r.k.every(v=>q.k.includes(v))))),ms=masks(ends);stats.cases++;if(a.length)stats.nonempty++;const g=opt(a,ms);assert(g===opt(raw,ms),"reduction mismatch");const A=orient(a,0,ms),B=orient(a,1,ms),e=Math.min(A.e,B.e),k=Math.min(A.k,B.k),ue=Math.min(A.ue,B.ue),uk=Math.min(A.uk,B.uk),pri=Math.min(A.pri,B.pri),ind=Math.min(A.ind,B.ind);assert(g<=k&&k<=e&&e<=ue&&k<=uk,"weighted bounds");if(e===g)stats.weightedExactExchange++;if(k===g)stats.weightedExactTight++;if(ue===g)stats.uniformExactExchange++;if(uk===g)stats.uniformExactTight++;if(e<ue)stats.weightedStrictImprovementExchange++;if(k<uk)stats.weightedStrictImprovementTight++;if(k<Math.min(Math.floor(pri+1e-9),Math.floor(ind+1e-9))){stats.weightedBeatBothPriorInteger++;if(examples.length<5)examples.push({es,ws,g,e,k,ue,uk,pri,ind})}}
return {stats,examples}}
console.log(JSON.stringify(experiment(),null,2));
