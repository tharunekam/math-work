function experiment(){
const E=[0,1,2,3,6,7,8,10,12,13,16],U=[4,5,9,11,14,15],T=[0,1,3,7,10,6],W=[2,4,5,8,9,11,12,13,14,15,16],h=E.length,t=W.length,n=h+t,N=h*t;
const sq=new Set([1,2,4,8,9,13,15,16]),red=(a,b)=>+sq.has((a-b+17)%17),assert=(b,m)=>{if(!b)throw Error(m)};
const all=x=>Array.from({length:x},(_,i)=>i),endpointMask=v=>(1<<Math.floor(v/t))|(1<<(h+v%t));
const side=v=>v<h?0:v<n?1:2;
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
function sat(a){function rec(x){while(true){let choice=-1,small=Infinity,changed=false;for(const {k,c} of a){if(k.some(v=>x[v]>=0&&x[v]!==c))continue;const free=k.filter(v=>x[v]<0);if(!free.length)return false;if(free.length===1){x[free[0]]=c^1;changed=true;break}if(free.length<small){choice=free[0];small=free.length}}if(changed)continue;if(choice<0)return true;const y=x.slice();x[choice]=0;y[choice]=1;return rec(x)||rec(y)}}return rec(Array(N).fill(-1))}
function pop(x){let a=0;while(x){a++;x&=x-1}return a}
function opt(a,ends){let best=ends.length;for(let z=0;z<(1<<ends.length);z++){const c=pop(z);if(c>=best)continue;const mask=ends.reduce((m,v,i)=>m|((z>>i&1)?1<<v:0),0);if(sat(a.filter(q=>!(q.mask&mask))))best=c}return best}
function matching(vs){const a=Array.from({length:h},()=>[]),m=Array(t).fill(-1);for(const v of vs)a[Math.floor(v/t)].push(v%t);function aug(e,seen){for(const w of a[e])if(!seen.has(w)){seen.add(w);if(m[w]<0||aug(m[w],seen)){m[w]=e;return true}}return false}let z=0;for(let e=0;e<h;e++)if(aug(e,new Set()))z++;return z}
function stats(a,c){const R=a.filter(q=>q.c===c),B=a.filter(q=>q.c!==c),miss=Array(N).fill(1);for(const q of R)for(const v of q.k)miss[v]*=1-1/q.k.length;
let count=0,loadE=Array(h).fill(0),loadW=Array(t).fill(0);let probs=[];
for(const q of B){for(const rr of R)assert(rr.k.filter(v=>q.k.includes(v)).length<=1,"opposite linearity");const prob=q.k.reduce((z,v)=>z*(1-miss[v]),1);count+=prob;probs.push(prob);const e=[...new Set(q.k.map(v=>Math.floor(v/t)))],w=[...new Set(q.k.map(v=>v%t))];
let i=e.reduce((u,v)=>loadE[u]>=loadE[v]?u:v),j=w.reduce((u,v)=>loadW[u]>=loadW[v]?u:v);loadE[i]+=prob;loadW[j]+=prob}
const charge=Math.min(count,loadE.reduce((s,v)=>s+Math.min(1,v),0),loadW.reduce((s,v)=>s+Math.min(1,v),0));
let product=1;for(const q of R){product*=q.k.length;if(product>10000)break}if(product<=10000){let total=0,actual=Array(B.length).fill(0),S=new Set();function rec(i){if(i===R.length){total++;for(let j=0;j<B.length;j++)if(B[j].k.every(v=>S.has(v)))actual[j]++;return}for(const v of R[i].k){let old=S.has(v);S.add(v);rec(i+1);if(!old)S.delete(v)}}rec(0);for(let j=0;j<B.length;j++)assert(Math.abs(actual[j]/total-probs[j])<1e-9,"exact probability mismatch");return{charge,count,checked:1,draws:total}}
return{charge,count,checked:0,draws:0}}
let rng=271825;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return Math.floor(rng/4294967296*n)}function sample(n,k){const a=all(n);for(let i=0;i<k;i++){let j=i+rand(n-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)}
const full=(1<<n)-1;let counts={cases:0,nonempty:0,exactProbabilityOrientations:0,enumeratedSelections:0,strictImprovementOverFair:0,strictImprovementOverUncapped:0,strictImprovementOverCoreMatching:0,exactBound:0},examples=[];
for(let i=0;i<1500;i++){const es=sample(h,1+rand(4)),ws=sample(t,1+rand(4)),ends=[...es,...ws.map(w=>h+w)],z=full^ends.reduce((m,v)=>m|(1<<v),0),a=peel(clauses.filter(x=>!(x.mask&z)));let g=opt(a,ends);counts.cases++;if(a.length)counts.nonempty++;const R=stats(a,0),B=stats(a,1);counts.exactProbabilityOrientations+=R.checked+B.checked;counts.enumeratedSelections+=R.draws+B.draws;
const fair=a.reduce((s,q)=>s+2**(-q.k.length),0),core=matching(new Set(a.flatMap(q=>q.k))),raw=Math.min(R.count,B.count),charge=Math.min(R.charge,B.charge),bound=Math.floor(charge+1e-9);
assert(g<=bound&&g<=Math.floor(fair+1e-9)&&g<=core,"invalid charge");if(bound<Math.floor(fair+1e-9))counts.strictImprovementOverFair++;if(bound<Math.floor(raw+1e-9))counts.strictImprovementOverUncapped++;if(bound<core)counts.strictImprovementOverCoreMatching++;if(bound===g)counts.exactBound++;if(bound<Math.min(core,Math.floor(fair+1e-9))&&examples.length<5)examples.push({es,ws,g,fair,core,raw,charge,bound})}
return{counts,examples}}
console.log(JSON.stringify(experiment(),null,2));
