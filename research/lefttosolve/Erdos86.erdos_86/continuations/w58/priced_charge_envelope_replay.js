"use strict";
function replay(){
const out={schema:1,graphs:{},row_masks:0,allocation_identities:0,literal_repairs:0,allocation_family_minima:0,subset_capacity_checks:0,strict_equal_split:0};
function ck(b){if(!b)throw Error("assertion")}
function pop(x){let n=0;while(x){x&=x-1;n++}return n}
let seed=81723;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
for(let n=2;n<=4;n++){
let N=1<<n,E=[],F=[],idx=new Map();
for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x>>i&1)){idx.set(x*n+i,E.length);E.push([x,i])}
const eid=(x,i)=>idx.get((x&~(1<<i))*n+i);
for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(x&(1<<i|1<<j)))F.push({i,j,e:[eid(x,i),eid(x^(1<<j),i),eid(x,j),eid(x^(1<<i),j)]});
const fm=F.map(f=>f.e.reduce((a,e)=>a|1n<<BigInt(e),0n)),valid=g=>fm.every(m=>(g&m)!==m),has=(g,e)=>Number(g>>BigInt(e)&1n),vac=g=>fm.filter(m=>(g&m)===0n).length;
let gs=[];if(n<=3){for(let g=0n;g<1n<<BigInt(E.length);g++)if(valid(g))gs.push(g)}else{for(let k=0;k<32;k++){let g=0n,a=E.map((_,i)=>i);for(let i=a.length-1;i>0;i--){let j=rnd()%(i+1);[a[i],a[j]]=[a[j],a[i]]}for(let e of a){let h=g|1n<<BigInt(e);if(valid(h)&&((rnd()>>>8)%5!==0||k%2===0))g=h}gs.push(g)}}
out.graphs[n]=gs.length;
for(let g of gs)for(let i=0;i<n;i++){
const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),row=sites.map(x=>eid(x,i)),rm=row.reduce((a,e)=>a|1n<<BigInt(e),0n);
const L=[],Z=[],lm=new Map();for(let x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),s=si.get(x),t=si.get(x^(1<<j));if(has(g,a)&&has(g,b)){lm.set(a,[L.length,0]);lm.set(b,[L.length,1]);L.push({a,b,s,t,x,j})}else if(!has(g,a)&&!has(g,b))Z.push({s,t})}
let phase=rnd();let labels=L.map(e=>(pop(e.x)^(phase>>e.j))&1);
let H=[];for(let f of F)if(f.i!==i&&f.j!==i){let p=f.e.filter(e=>has(g,e));if(p.length&&p.every(e=>lm.has(e))&&p.every(e=>{let [k,b]=lm.get(e);return labels[k]===b}))H.push(p.map(e=>lm.get(e)[0]))}
let oldH=F.filter(f=>f.i!==i&&f.j!==i&&f.e.every(e=>!has(g,e))).length;
let best=Infinity,cutData=[];const inside=(T,e)=>(T>>e.s&1)&&(T>>e.t&1),outside=(T,e)=>!(T>>e.s&1)&&!(T>>e.t&1);
for(let T=0;T<1<<K;T++){
let D=L.map((e,k)=>inside(T,e)?k:-1).filter(k=>k>=0),S=new Set(D),z=Z.filter(e=>outside(T,e)).length;
let h=H.filter(f=>f.every(k=>S.has(k))).length,alloc=H.map(f=>f.find(k=>!S.has(k))??f[0]),cost=alloc.filter(k=>S.has(k)).length;
ck(cost===h);out.allocation_identities++;let equal=H.reduce((v,f)=>v+f.filter(k=>S.has(k)).length/f.length,0);ck(equal+1e-8>=h);if(equal>h+1e-8)out.strict_equal_split++;
let base=g&~rm;for(let k=0;k<K;k++)if(T>>k&1)base|=1n<<BigInt(row[k]);for(let k of D)base&=~(1n<<BigInt(labels[k]?L[k].b:L[k].a));ck(valid(base)&&vac(base)===oldH+z+h);out.literal_repairs++;
let b=K-pop(T)+D.length+z;best=Math.min(best,b+h);cutData.push({S,b});out.row_masks++;
}
let count=H.reduce((a,f)=>a*f.length,1);if(count<=128){let minimum=Infinity;function rec(k,a){if(k===H.length){for(let {S,b} of cutData)minimum=Math.min(minimum,b+a.filter(x=>S.has(x)).length);return}for(let x of H[k])rec(k+1,[...a,x])}rec(0,[]);ck(minimum===best);out.allocation_family_minima++}
if(L.length<=12)for(let mask=0;mask<1<<L.length;mask++){
let c=H.filter(f=>f.every(k=>mask>>k&1)).length,alloc=H.map(f=>f.find(k=>!(mask>>k&1))??f[0]);ck(alloc.filter(k=>mask>>k&1).length===c);out.subset_capacity_checks++;
}
}
}
return out}
console.log(JSON.stringify(replay(),null,2));
