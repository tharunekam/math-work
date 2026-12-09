"use strict";
function replay(){
const out={schema:1,graphs:{},row_masks:0,phase_repairs:0,expectations:0,matching_bounds:0,strict_mean_improvements:0,strict_matching_improvements:0,strict_optimum_improvements:0};
function ck(x){if(!x)throw Error("assertion")}
function pop(x){let n=0;while(x){x&=x-1;n++}return n}
let seed=5836;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
for(let n=2;n<=5;n++){
let N=1<<n,E=[],F=[],idx=new Map();
for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x>>i&1)){idx.set(x*n+i,E.length);E.push([x,i])}
function eid(x,i){return idx.get((x&~(1<<i))*n+i)}
for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(x&(1<<i|1<<j)))F.push({i,j,e:[eid(x,i),eid(x^(1<<j),i),eid(x,j),eid(x^(1<<i),j)]})
const masks=F.map(f=>f.e.reduce((a,e)=>a|1n<<BigInt(e),0n)),full=(1n<<BigInt(E.length))-1n;
const valid=g=>masks.every(m=>(g&m)!==m),vac=g=>masks.filter(m=>(g&m)===0n).length,has=(g,e)=>Number(g>>BigInt(e)&1n);
let gs=[];if(n<=3){for(let g=0n;g<=full;g++)if(valid(g))gs.push(g)}else{for(let s=0;s<8;s++){let g=0n;let a=E.map((_,i)=>i);for(let i=a.length-1;i>0;i--){let j=rnd()%(i+1);[a[i],a[j]]=[a[j],a[i]]}for(let e of a){let h=g|1n<<BigInt(e);if(valid(h)&&(s%2===0||rnd()%4!==0))g=h}gs.push(g)}}
out.graphs[n]=gs.length;
for(let g of gs)for(let i=0;i<n;i++){
const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),axes=Array.from({length:n},(_,j)=>j).filter(j=>j!==i);
const row=sites.map(x=>eid(x,i)),rowmask=row.reduce((a,e)=>a|1n<<BigInt(e),0n);
const L=[],Z=[],lmap=new Map();for(let x of sites)for(let j of axes)if(!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),s=si.get(x),t=si.get(x^(1<<j));if(has(g,a)&&has(g,b)){lmap.set(a,[L.length,0]);lmap.set(b,[L.length,1]);L.push({a,b,s,t,j,p:pop(x)%2})}else if(!has(g,a)&&!has(g,b))Z.push({s,t})}
const H=[];for(let f of F)if(f.i!==i&&f.j!==i){let present=f.e.filter(e=>has(g,e));if(present.length&&present.every(e=>lmap.has(e)))H.push(present.map(e=>lmap.get(e)))}
const oldT=row.reduce((a,e,k)=>a|has(g,e)<<k,0),inside=(T,e)=>(T>>e.s&1)&&(T>>e.t&1),outside=(T,e)=>!(T>>e.s&1)&&!(T>>e.t&1);
let bestHard=Infinity,bestIndependent=Infinity,bestMatched=Infinity;
const all=n<=4?Array.from({length:1<<K},(_,t)=>t):Array.from({length:32},()=>rnd()&((1<<K)-1));if(n===5)all.push(oldT);
const oldHorizontal=F.filter(f=>f.i!==i&&f.j!==i&&f.e.every(e=>!has(g,e))).length;
for(let T of all){out.row_masks++;let D=L.map((e,k)=>inside(T,e)?k:-1).filter(k=>k>=0),ds=new Set(D),z=Z.filter(e=>outside(T,e)).length;
let active=H.filter(f=>f.every(([k])=>ds.has(k))),single=0,adj=0,ind8=0;
let W=Array.from({length:n},()=>Array(n).fill(0));
for(let f of active){ind8+=8/(1<<f.length);if(f.length===1)single++;if(f.length===2){let a=L[f[0][0]],b=L[f[1][0]];if(a.j!==b.j){adj++;let j=Math.min(a.j,b.j),k=Math.max(a.j,b.j);W[j][k]+=a.p===b.p?1:-1}}}
function matching(a){if(a.length<2)return 0;let [j,...rest]=a,best=matching(rest);for(let k of rest)best=Math.max(best,Math.abs(W[Math.min(j,k)][Math.max(j,k)])+matching(rest.filter(t=>t!==k)));return best}
let mw=matching(axes),mean4=2*single+adj,match4=mean4-mw;ck(2*mean4<=ind8);ck(match4>=0);if(2*mean4<ind8)out.strict_mean_improvements++;if(mw)out.strict_matching_improvements++;
let base=g&~rowmask;for(let k=0;k<K;k++)if(T>>k&1)base|=1n<<BigInt(row[k]);
let total=0,min=Infinity;
for(let phase=0;phase<(1<<axes.length);phase++){
let h=base,labels=L.map(e=>e.p^(phase>>axes.indexOf(e.j)&1));
for(let k of D){let e=L[k];h&=~(1n<<BigInt(labels[k]?e.b:e.a))}
ck(valid(h));let v=vac(h)-oldHorizontal-z;ck(v===active.filter(f=>f.every(([k,b])=>labels[k]===b)).length);total+=v;min=Math.min(min,v);out.phase_repairs++;
}
ck(total*4===mean4*(1<<axes.length));out.expectations++;ck(4*min<=match4);out.matching_bounds++;
let baseCost=8*(K-pop(T)+D.length+z);bestIndependent=Math.min(bestIndependent,baseCost+ind8);bestMatched=Math.min(bestMatched,baseCost+2*match4);if(!D.length)bestHard=Math.min(bestHard,baseCost);
}
ck(bestMatched<=bestIndependent);if(bestMatched<bestIndependent)out.strict_optimum_improvements++;
}
}
return out;
}
console.log(JSON.stringify(replay(),null,2));
