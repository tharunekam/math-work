function experiment(){
const cases=[[91,74,25,30],[133,102,43,47],[217,25,64,72],[247,178,81,84],[1729,1166,549,506],[2821,893,999,862]];
const N=(a,b)=>a*a-a*b+b*b;
const orbit=(a,b)=>[[a,b],[a-b,a],[-b,a-b],[-a,-b],[b-a,-a],[b,b-a]];
const cmp=(a,b)=>a[0]-b[0]||a[1]-b[1];
function solve([q,r,cap,prior]){
const mod=x=>(x%q+q)%q, rs=[r,mod(-1-r)],m=(q-1)/6,n=3*m,sz=2*n;
const res=(z,t)=>mod(z[0]+t*z[1]);
const ids=rs.map(t=>{const a=new Int32Array(q).fill(-1);let k=0;for(let x=1;x<q;x++)if(a[x]<0){for(let z of orbit(x,0))a[res(z,t)]=k;k++}if(k!==m)throw Error("orbits");return a});
let Z=[],lim=Math.ceil(Math.sqrt(4*q))+1;
for(let a=-lim;a<=lim;a++)for(let b=-lim;b<=lim;b++)if((a||b)&&3*N(a,b)<=4*q&&cmp([a,b],orbit(a,b).sort(cmp)[0])===0)Z.push([a,b]);
Z.sort((a,b)=>N(...a)-N(...b)||cmp(a,b));
let rows=Array.from({length:m},()=>[]);
for(let z of Z){let i=ids[0][res(z,rs[0])],j=ids[1][res(z,rs[1])];if(i>=0&&j>=0)rows[i].push([N(...z),j,z])}
function match(c){let matched=Array(m).fill(null);function visit(i,seen){for(let [k,j,z] of rows[i]){if(k>c)break;if(seen[j])continue;seen[j]=1;if(!matched[j]||visit(matched[j][0],seen)){matched[j]=[i,z];return true}}return false}
let total=0;for(let i=0;i<m;i++)total+=visit(i,new Uint8Array(m));return {total,matched}}
let mm=match(cap);if(mm.total!==m||match(cap-1).total===m)throw Error("cap");
let reps=mm.matched.map(x=>x[1]).sort(cmp),W=reps.flatMap(z=>orbit(...z));
for(let t of rs)if(new Set(W.map(z=>res(z,t))).size!==sz||W.some(z=>res(z,t)===0))throw Error("transversal");
let bundles=new Map(),allPairs=0;
for(let i=0;i<sz;i++)for(let j=0;j<i;j++){let L=N(W[i][0]-W[j][0],W[i][1]-W[j][1]);if(!bundles.has(L))bundles.set(L,[]);bundles.get(L).push(i,j);allPairs++}
function fresh(){return new Int32Array(sz).fill(-1)}
function root(d,i){while(d[i]>=0){if(d[d[i]]>=0)d[i]=d[d[i]];i=d[i]}return i}
function merge(d,i,j){i=root(d,i);j=root(d,j);if(i===j)return false;if(d[i]>d[j])[i,j]=[j,i];d[i]+=d[j];d[j]=i;return true}
let mask=(1n<<BigInt(n+1))-1n;
function feasible(d){let b=1n;for(let k of d)if(k<0){if(-k>n)return false;b=(b|(b<<BigInt(-k)))&mask}return !!(b&(1n<<BigInt(n)))}
let labels=[],forced=[];
for(let [L,E] of bundles){let d=fresh(),F=[];for(let k=0;k<E.length;k+=2)if(merge(d,E[k],E[k+1]))F.push(E[k],E[k+1]);let can=feasible(d);if(!can)forced.push(L);labels.push({L,edgeCount:E.length/2,F,can})}
bundles.clear();
function partition(d){let ids=[],prev=new Int32Array(n+1).fill(-1);prev[0]=-2;for(let i=0;i<sz;i++)if(d[i]<0){let k=-d[i];ids.push(i);for(let j=n;j>=k;j--)if(prev[j]===-1&&prev[j-k]!==-1)prev[j]=i}if(prev[n]===-1)throw Error("DP");
let chosen=new Set();for(let j=n;j>0;){let i=prev[j];chosen.add(i);j+=d[i]}return W.map((_,i)=>chosen.has(root(d,i))?1:0)}
function replay(bits){let actual=new Set(),edges=0;for(let i=0;i<sz;i++)for(let j=0;j<i;j++)if(bits[i]!==bits[j]){actual.add(N(W[i][0]-W[j][0],W[i][1]-W[j][1]));edges++}if(edges!==n*n)throw Error("balance");return {K:actual.size,edges,labels:[...actual].sort((a,b)=>a-b)}}
let best=null,trials=[];
for(let t=0;t<8;t++){let order=labels.filter(x=>x.can);let s=1234567+q+1000*t;
function random(){s=(Math.imul(s,1664525)+1013904223)>>>0;return s/4294967296}
if(t===0)order.sort((a,b)=>b.L-a.L);else if(t===1)order.sort((a,b)=>a.edgeCount-b.edgeCount||b.L-a.L);else if(t===2)order.sort((a,b)=>a.L-b.L);else {order=order.map(x=>({x,key:random()*(t<5?1:Math.sqrt(x.edgeCount))})).sort((a,b)=>a.key-b.key).map(x=>x.x)}
let d=fresh(),deleted=0;for(let x of order){let h=d.slice();for(let k=0;k<x.F.length;k+=2)merge(h,x.F[k],x.F[k+1]);if(feasible(h)){d=h;deleted++}}
let bits=partition(d),rr=replay(bits);if(rr.K!==labels.length-deleted)throw Error("maximal deletion replay");if(forced.some(L=>!rr.labels.includes(L)))throw Error("forced");trials.push({t,deleted,K:rr.K});if(!best||rr.K<best.K)best={...rr,bits:bits.join(""),trial:t}}
return {q,r,cap,n,prior,ambientLabels:labels.length,allPairs,forced:forced.sort((a,b)=>a-b),trials,best,reps}
}
return cases.map(solve)
}
console.log(JSON.stringify(experiment()));
