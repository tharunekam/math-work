function experiment(){
const E=[0,1,2,3,6,7,8,10,12,13,16],U=[4,5,9,11,14,15],T=[0,1,3,7,10,6],W=[2,4,5,8,9,11,12,13,14,15,16],h=E.length,t=W.length,n=h+t;
const sq=new Set([1,2,4,8,9,13,15,16]),red=(a,b)=>+sq.has((a-b+17)%17),assert=(b,m)=>{if(!b)throw Error(m)};
const all=x=>Array.from({length:x},(_,i)=>i),endpointMask=v=>(1<<Math.floor(v/t))|(1<<(h+v%t)),side=v=>v<h?0:v<n?1:2;
function col(a,b){let s=side(a),r=side(b);if(s===0&&r===1)return null;
if(s===0&&r===0)return red(E[a],E[b]);if(s===1&&r===1)return red(W[a-h],W[b-h]);if(s===0&&r===2)return red(E[a],U[b-n]);if(s===1&&r===2)return red(W[a-h],T[b-n]);return red(U[a-n],U[b-n])}
const uniq=new Map();
for(let a=0;a<n+U.length;a++)for(let b=a+1;b<n+U.length;b++)for(let c=b+1;c<n+U.length;c++)for(let d=c+1;d<n+U.length;d++){
const A=[a,b,c,d],es=A.filter(v=>side(v)===0),ws=A.filter(v=>side(v)===1);if(!es.length||!ws.length)continue;
const colors=new Set();for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const x=col(A[i],A[j]);if(x!==null)colors.add(x)}
if(colors.size!==1)continue;const k=es.flatMap(e=>ws.map(w=>e*t+w-h)),color=[...colors][0],mask=k.reduce((m,v)=>m|endpointMask(v),0);
uniq.set(color+":"+k.join(","),{k,c:color,mask});}
const clauses=[...uniq.values()];
function peel(a){let P=new Set(a.flatMap(x=>x.k));while(true){const live=a.filter(x=>x.k.every(v=>P.has(v))),A=[new Set(),new Set()];for(const x of live)for(const v of x.k)A[x.c].add(v);const Q=new Set([...P].filter(v=>A[0].has(v)&&A[1].has(v)));if(Q.size===P.size)return live;P=Q}}
function sat(a){function rec(x){while(true){let choice=-1,small=Infinity,changed=false;for(const {k,c} of a){if(k.some(v=>x[v]>=0&&x[v]!==c))continue;const free=k.filter(v=>x[v]<0);if(!free.length)return false;if(free.length===1){x[free[0]]=c^1;changed=true;break}if(free.length<small){choice=free[0];small=free.length}}if(changed)continue;if(choice<0)return true;const y=x.slice();x[choice]=0;y[choice]=1;return rec(x)||rec(y)}}return rec(Array(h*t).fill(-1))}
function pop(x){let a=0;while(x){a++;x&=x-1}return a}
function masks(ends){return all(1<<ends.length).map(z=>({cost:pop(z),mask:ends.reduce((m,v,i)=>m|((z>>i&1)?1<<v:0),0)}))}
function opt(a,ms){let best=Infinity;for(const {cost,mask} of ms)if(cost<best&&sat(a.filter(q=>!(q.mask&mask))))best=cost;return best}
function fact(n){let x=1;for(let i=2;i<=n;i++)x*=i;return x}
let stats={cases:0,nonempty:0,blueEvents:0,bruteOrderChecks:0,bruteOrders:0,dpStates:0,strictProbabilityImprovements:0,strictProbabilityWorsenings:0,priorityBetterCapped:0,priorityWorseCapped:0,priorityBetterInteger:0,priorityWorseInteger:0,priorityExact:0,independentExact:0,readBoundChecks:0},examples=[];
function probability(R,B){
const incident=B.k.map(p=>R.filter(q=>q.k.includes(p)));
for(const a of R)assert(a.k.filter(p=>B.k.includes(p)).length<=1,"linearity");
const vars=[...new Set([...B.k,...incident.flatMap(f=>f.flatMap(q=>q.k))])],M=vars.length;
assert(M<=16,"size cap");const ids=new Map(vars.map((p,i)=>[p,i])),mask=(a)=>a.reduce((x,p)=>x|(1<<ids.get(p)),0);
const bmask=mask(B.k),restr=new Map(B.k.map((p,i)=>[ids.get(p),incident[i].map(a=>mask(a.k.filter(v=>v!==p)))]));
const dp=new Float64Array(1<<M);dp[0]=1;
for(let P=0;P<dp.length;P++){if(!dp[P])continue;stats.dpStates++;for(let j=0;j<M;j++)if(!(P&(1<<j))&&(!(bmask&(1<<j))||restr.get(j).some(a=>!(a&P))))dp[P|(1<<j)]+=dp[P]}
const good=dp.at(-1),total=fact(M),p=good/total;assert(Number.isSafeInteger(good)&&good<=total,"integer DP");
if(M<=7){let count=0,order=[];function rec(mask){if(order.length===M){const rank=new Map(order.map((v,i)=>[v,i]));if(B.k.every(v=>R.some(a=>a.k.includes(v)&&a.k.every(x=>rank.get(v)<=rank.get(x)))))count++;return}for(let j=0;j<M;j++)if(!(mask&(1<<j))){order.push(vars[j]);rec(mask|(1<<j));order.pop()}}rec(0);assert(count===good,"brute mismatch");stats.bruteOrderChecks++;stats.bruteOrders+=total;}
const competitor=incident.map((f,i)=>new Set(f.flatMap(a=>a.k.filter(v=>v!==B.k[i]))));
const outside=vars.filter(v=>!B.k.includes(v)),d=Math.max(1,...outside.map(x=>competitor.filter(C=>C.has(x)).length));
let bound=1,ind=1;for(let i=0;i<B.k.length;i++){const f=incident[i],D=f.length;ind*=1-f.reduce((x,a)=>x*(1-1/a.k.length),1);if(!D){bound=0;continue}let a=Math.min(...f.map(q=>q.k.length))-1;if(!a)continue;let b=Math.min(1,(Math.log(D)+fact(d)**(1/d))/a,(D*fact(d)*fact(a)/fact(a+d))**(1/d));const common=[...competitor[i]].filter(v=>f.every(q=>q.k.includes(v))).length;if(common)b=Math.min(b,(fact(d)*fact(common)/fact(common+d))**(1/d));bound*=b;}
assert(p<=bound+1e-12,"read moment upper bound");stats.readBoundChecks++;stats.blueEvents++;if(p<ind-1e-12)stats.strictProbabilityImprovements++;if(p>ind+1e-12)stats.strictProbabilityWorsenings++;return{p,ind,bound}}
function capped(a,ms){return Math.min(...ms.map(({cost,mask})=>cost+a.reduce((s,q)=>s+((q.mask&mask)?0:q.p),0)))}
function orient(a,c,ms){const R=a.filter(q=>q.c===c),B=a.filter(q=>q.c!==c),q=B.map(b=>({...b,...probability(R,b)}));return{p:capped(q,ms),ind:capped(q.map(x=>({...x,p:x.ind})),ms),bound:capped(q.map(x=>({...x,p:x.bound})),ms)}}
let rng=271825;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*n)}function sample(n,k){const a=all(n);for(let i=0;i<k;i++){let j=i+rand(n-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)}
const full=(1<<n)-1;
for(let i=0;i<1000;i++){const es=sample(h,1+rand(4)),ws=sample(t,1+rand(4)),ends=[...es,...ws.map(w=>h+w)],z=full^ends.reduce((m,v)=>m|(1<<v),0),raw=clauses.filter(x=>!(x.mask&z));const a=peel(raw.filter(q=>!raw.some(r=>r.c===q.c&&r.k.length<q.k.length&&r.k.every(v=>q.k.includes(v))))),ms=masks(ends);stats.cases++;if(a.length)stats.nonempty++;const g=opt(a,ms);assert(g===opt(raw,ms),"minimal reduction/peel mismatch");const A=orient(a,0,ms),B=orient(a,1,ms),p=Math.min(A.p,B.p),ind=Math.min(A.ind,B.ind),bound=Math.min(A.bound,B.bound);assert(g<=p+1e-9&&g<=ind+1e-9&&p<=bound+1e-9,"capped bound");const pi=Math.floor(p+1e-9),ii=Math.floor(ind+1e-9);
if(p<ind-1e-12)stats.priorityBetterCapped++;if(p>ind+1e-12)stats.priorityWorseCapped++;if(pi<ii){stats.priorityBetterInteger++;if(examples.length<5)examples.push({es,ws,g,p,ind,bound})}if(pi>ii)stats.priorityWorseInteger++;if(pi===g)stats.priorityExact++;if(ii===g)stats.independentExact++;}
return {stats,examples}}
console.log(JSON.stringify(experiment(),null,2));
