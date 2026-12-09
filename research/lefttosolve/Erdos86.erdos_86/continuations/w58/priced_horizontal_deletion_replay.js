"use strict";
function replay(){
const out={schema:1,graphs:{},row_masks:0,repair_outcomes:0,exact_expectations:0,capacity_inequalities:0,strict_relaxations:0,detected_extra_improvements:0,global_optimum_checks:0};
function pop(x){let n=0;while(x){x&=x-1;n++}return n}
function ck(x){if(!x)throw Error("assertion")}
let seed=1928374;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
for(let n=2;n<=5;n++){
let N=1<<n,E=[],F=[],idx=new Map();
for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x>>i&1)){idx.set(x*n+i,E.length);E.push([x,i])}
function eid(x,i){return idx.get((x&~(1<<i))*n+i)}
for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(x&(1<<i|1<<j)))F.push({i,j,e:[eid(x,i),eid(x^(1<<j),i),eid(x,j),eid(x^(1<<i),j)]})
const masks=F.map(f=>f.e.reduce((a,e)=>a|1n<<BigInt(e),0n)),full=(1n<<BigInt(E.length))-1n;
const valid=g=>masks.every(m=>(g&m)!==m), vac=g=>masks.filter(m=>(g&m)===0n).length, has=(g,e)=>Number(g>>BigInt(e)&1n);
let gs=[];
if(n<=3){for(let g=0n;g<=full;g++)if(valid(g))gs.push(g)}else{for(let s=0;s<16;s++){let g=0n;let a=E.map((_,i)=>i);for(let i=a.length-1;i>0;i--){let j=rnd()%(i+1);[a[i],a[j]]=[a[j],a[i]]}for(let e of a){let h=g|1n<<BigInt(e);if(valid(h)&&(s%2===0||rnd()%4!==0))g=h}gs.push(g)}}
out.graphs[n]=gs.length;
let opt={};if(n<=3)for(let price of [0,1,3])opt[price]=Math.max(...gs.map(g=>E.reduce((s,_,i)=>s+has(g,i),0)-price*vac(g)));
for(let g of gs)for(let i=0;i<n;i++){
const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k]));
const row=sites.map(x=>eid(x,i)),rowmask=row.reduce((a,e)=>a|1n<<BigInt(e),0n);
const L=[],Z=[],lmap=new Map();for(let x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),s=si.get(x),t=si.get(x^(1<<j));if(has(g,a)&&has(g,b)){lmap.set(a,[L.length,0]);lmap.set(b,[L.length,1]);L.push({a,b,s,t})}else if(!has(g,a)&&!has(g,b))Z.push({s,t})}
const H=[];for(let f of F)if(f.i!==i&&f.j!==i){let present=f.e.filter(e=>has(g,e));if(present.length&&present.every(e=>lmap.has(e)))H.push(present.map(e=>lmap.get(e)))}
const oldT=row.reduce((a,e,k)=>a|has(g,e)<<k,0),inside=(T,e)=>(T>>e.s&1)&&(T>>e.t&1),outside=(T,e)=>!(T>>e.s&1)&&!(T>>e.t&1);
const B=[0,1,3].map(p=>24*(K-pop(oldT)+p*Z.filter(e=>outside(oldT,e)).length));
const bestHard=[Infinity,Infinity,Infinity],bestSoft=[Infinity,Infinity,Infinity],bestLiteral=[Infinity,Infinity,Infinity];
const all=n<=4?Array.from({length:1<<K},(_,t)=>t):Array.from({length:32},()=>rnd()&((1<<K)-1));if(n===5)all.push(oldT);
for(let T of all){out.row_masks++;let D=L.map((e,k)=>inside(T,e)?k:-1).filter(k=>k>=0),Dset=new Set(D),z=Z.filter(e=>outside(T,e)).length;
let chosenH=H.filter(f=>f.every(([k])=>Dset.has(k)));
let expect=chosenH.reduce((a,f)=>a+24/(1<<f.length),0);
let weight=0;for(let f of H)for(let [k] of f)if(Dset.has(k))weight+=24/((1<<f.length)*f.length);
ck(expect<=weight);out.capacity_inequalities++;
let base=g&~rowmask;for(let k=0;k<K;k++)if(T>>k&1)base|=1n<<BigInt(row[k]);
const oldHorizontal=F.filter(f=>f.i!==i&&f.j!==i&&f.e.every(e=>!has(g,e))).length;
let total=0,min=Infinity;const exhaustive=D.length<=8, samples=exhaustive?1<<D.length:16;
for(let m=0;m<samples;m++){
let h=base;for(let k=0;k<D.length;k++){let e=L[D[k]],bit=exhaustive?(m>>k&1):(rnd()&1);h&=~(1n<<BigInt(bit?e.b:e.a))}
ck(valid(h));let v=vac(h)-oldHorizontal-z;ck(v>=0);total+=v;min=Math.min(min,v);out.repair_outcomes++;
}
if(exhaustive){ck(total*24===expect*samples);out.exact_expectations++}
for(let q=0;q<3;q++){let p=[0,1,3][q];let c=24*(K-pop(T)+D.length+p*z)+p*weight, literal=24*(K-pop(T)+D.length+p*(z+min));if(exhaustive)ck(literal<=c);bestSoft[q]=Math.min(bestSoft[q],c);bestLiteral[q]=Math.min(bestLiteral[q],literal);if(!D.length)bestHard[q]=Math.min(bestHard[q],c)}
}
if(n<=4)for(let q=0;q<3;q++){ck(bestSoft[q]<=bestHard[q]);if(bestSoft[q]<bestHard[q])out.strict_relaxations++;if(bestSoft[q]<B[q]&&bestHard[q]===B[q])out.detected_extra_improvements++;if(n<=3){let p=[0,1,3][q],score=E.reduce((s,_,e)=>s+has(g,e),0)-p*vac(g);if(score===opt[p]){ck(bestSoft[q]===B[q]);out.global_optimum_checks++}}}
}
}
return out
}
console.log(JSON.stringify(replay(),null,2));
