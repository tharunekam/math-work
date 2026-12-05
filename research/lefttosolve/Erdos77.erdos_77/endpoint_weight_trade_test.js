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

let rng=271825;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*n)}function sample(n,k){const a=all(n);for(let i=0;i<k;i++){let j=i+rand(n-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)}
const full=(1<<n)-1;let stats={cases:0,satNonempty:0,orientationTests:0,allDominated:0,bothDominated:0,strictAll:0},examples=[];
function orient(a,c,ends){
 const R=a.filter(q=>q.c===c),B=a.filter(q=>q.c!==c),vs=[...new Set(a.flatMap(q=>q.k))],M=vs.length,id=new Map(vs.map((p,i)=>[p,i])),mask=k=>k.reduce((x,p)=>x|(1<<id.get(p)),0),rm=R.map(q=>mask(q.k)),bm=B.map(q=>mask(q.k)),full=(1<<M)-1;
 assert(M<=16,"size cap");
 for(const x of rm)for(const y of bm)assert(pop(x&y)<=1,"opposite linearity");
 const deg=x=>ends.map(e=>vs.reduce((s,p,i)=>s+(((x>>i)&1)&&((endpointMask(p)>>e)&1)?1:0),0));
 let good=[],bad=[];for(let x=0;x<=full;x++){if(!rm.every(y=>x&y))continue;if(vs.some((p,i)=>(x&(1<<i))&&rm.every(y=>(x^(1<<i))&y)))continue;let d=deg(x);(bm.every(y=>(x&y)!==y)?good:bad).push({x,d})}
 if(!good.length)return null;
 const cert=good.map(g=>({g,b:bad.find(b=>b.d.every((v,i)=>v<=g.d[i]))||null}));
 const covered=cert.every(q=>q.b);
 const strict=good.every(g=>bad.some(b=>b.d.every((v,i)=>v<=g.d[i])&&b.d.some((v,i)=>v<g.d[i])));
 return {covered,strict,good:good.length,bad:bad.length,vs,cert:covered?cert:undefined};
}
function residual(es,ws){const ends=[...es,...ws.map(w=>h+w)],z=full^ends.reduce((m,v)=>m|(1<<v),0),raw=clauses.filter(x=>!(x.mask&z)),minimal=raw.filter(q=>!raw.some(r=>r.c===q.c&&r.k.length<q.k.length&&r.k.every(v=>q.k.includes(v)))),a=peel(minimal);return {ends,raw,a}}
for(let i=0;i<3000;i++){const es=sample(h,1+rand(4)),ws=sample(t,1+rand(4)),{ends,raw,a}=residual(es,ws);stats.cases++;assert(sat(a)===sat(raw),"core feasibility");if(!a.length||!sat(a))continue;stats.satNonempty++;const A=orient(a,0,ends),B=orient(a,1,ends);for(const q of [A,B])if(q){stats.orientationTests++;if(q.covered)stats.allDominated++;if(q.strict)stats.strictAll++}if(A?.covered&&B?.covered)stats.bothDominated++;if((A?.covered||B?.covered)&&examples.length<5)examples.push({es,ws,ends,a,A,B});}
const es=[2,0,10],ws=[4,5,10,2],{ends,raw,a}=residual(es,ws);
const example={es,ws,ends,oldLabels:es.map(i=>E[i]),newLabels:ws.map(i=>W[i]),raw,a,rawA:orient(raw,0,ends),rawB:orient(raw,1,ends),coreA:orient(a,0,ends),coreB:orient(a,1,ends)};
assert(sat(raw)&&example.rawA.covered&&example.rawB.covered&&example.rawB.strict&&example.coreA.covered&&example.coreB.covered,"two-orientation obstruction");
return {stats,examples,example};
}
console.log(JSON.stringify(experiment(),null,2));
