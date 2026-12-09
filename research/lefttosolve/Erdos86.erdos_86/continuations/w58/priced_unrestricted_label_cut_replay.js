"use strict";
function replay(){
const out={schema:1,graphs:{},masks:0,assignments:0,literal_checks:0,paired_triples:0,cut_identities:0,strict_phase_improvements:0,strict_price_improvements:0,first:null};
const ck=(x)=>{if(!x)throw Error("assertion")},pop=x=>{let a=0;for(;x;x&=x-1)a++;return a};
let seed=7258;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
for(let n=2;n<=5;n++){
const N=1<<n,E=[],F=[],idx=new Map();
for(let x=0;x<N;x++)for(let j=0;j<n;j++)if(!(x>>j&1)){idx.set(x*n+j,E.length);E.push([x,j])}
const eid=(x,j)=>idx.get((x&~(1<<j))*n+j),has=(g,e)=>Number(g>>BigInt(e)&1n);
for(let x=0;x<N;x++)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)if(!(x&(1<<j|1<<k)))F.push({j,k,x,e:[eid(x,j),eid(x^(1<<k),j),eid(x,k),eid(x^(1<<j),k)]});
const fm=F.map(f=>f.e.reduce((a,e)=>a|1n<<BigInt(e),0n)),valid=g=>fm.every(m=>(g&m)!==m),vac=g=>fm.filter(m=>(g&m)===0n).length;
let gs=[];if(n<=3){for(let g=0n;g<1n<<BigInt(E.length);g++)if(valid(g))gs.push(g)}
else {for(let s=0;s<12;s++){let g=0n,a=E.map((_,j)=>j);for(let j=a.length-1;j>0;j--){let k=rnd()%(j+1);[a[j],a[k]]=[a[k],a[j]]}for(let e of a){let h=g|1n<<BigInt(e);if(valid(h)&&(s%2===0||rnd()%4!==0))g=h}gs.push(g)}}
out.graphs[n]=gs.length;
for(let g of gs)for(let i=0;i<n;i++){
const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),row=sites.map(x=>eid(x,i)),rm=row.reduce((a,e)=>a|1n<<BigInt(e),0n),L=[],Z=[],lm=new Map();
for(let x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),s=si.get(x),t=si.get(x^(1<<j));if(has(g,a)&&has(g,b)){lm.set(a,[L.length,0]);lm.set(b,[L.length,1]);L.push({a,b,s,t,j,p:pop(x)%2})}else if(!has(g,a)&&!has(g,b))Z.push({s,t})}
const H=F.filter(f=>f.j!==i&&f.k!==i).map(f=>f.e.filter(e=>has(g,e))).filter(a=>a.length&&a.every(e=>lm.has(e))).map(a=>a.map(e=>lm.get(e)));
const oldh=F.filter(f=>f.j!==i&&f.k!==i&&f.e.every(e=>!has(g,e))).length;
const oldT=row.reduce((a,e,k)=>a|has(g,e)<<k,0),all=n<=4?Array.from({length:1<<K},(_,t)=>t):Array.from({length:32},()=>rnd()&((1<<K)-1));if(n===5)all.push(oldT);
let best=Infinity,phasebest=Infinity;
for(let T of all){
const D=L.map((e,k)=>(T>>e.s&1)&&(T>>e.t&1)?k:-1).filter(k=>k>=0),m=D.length;if(m>12)continue;
const dm=new Map(D.map((k,u)=>[k,u])),act=H.filter(f=>f.every(([k])=>dm.has(k))).map(f=>f.map(([k,b])=>[dm.get(k),b])),z=Z.filter(e=>!(T>>e.s&1)&&!(T>>e.t&1)).length;
let C=0,h=Array(m).fill(0),W=Array.from({length:m},()=>Array(m).fill(0)),pairs=[];
for(let f of act){
const b=f[0][1],a=b?-1:1;ck(f.every(([u,d])=>d===b));
if(f.length===1){C+=2;h[f[0][0]]+=2*a}
if(f.length===2){let u=f[0][0],v=f[1][0];C++;h[u]+=a;h[v]+=a;W[u][v]++;W[v][u]++}
if(f.length===3){
const ids=f.map(x=>x[0]).sort((a,b)=>a-b).join(",");
ck(act.some(q=>q.length===3&&q[0][1]!==b&&q.map(x=>x[0]).sort((a,b)=>a-b).join(",")===ids));
if(b===0){C++;out.paired_triples++;for(let a=0;a<3;a++)for(let b=a+1;b<3;b++){let u=f[a][0],v=f[b][0];W[u][v]++;W[v][u]++}}
}
for(let a=0;a<f.length;a++)for(let b=a+1;b<f.length;b++){let u=f[a][0],v=f[b][0];if(L[D[u]].j===L[D[v]].j)pairs.push([u,v])}
}
let totalW=0;for(let u=0;u<m;u++){totalW+=Math.abs(h[u]);for(let v=u+1;v<m;v++)totalW+=W[u][v]}
let base=g&~rm;for(let k=0;k<K;k++)if(T>>k&1)base|=1n<<BigInt(row[k]);
let mn=Infinity,pm=Infinity;
for(let mask=0;mask<1<<m;mask++){
let graph=base;const s=D.map((_,u)=>mask>>u&1?-1:1);
for(let u=0;u<m;u++){let e=L[D[u]];graph&=~(1n<<BigInt(mask>>u&1?e.b:e.a))}
let q=C,cut=0;for(let u=0;u<m;u++){q+=h[u]*s[u];if(h[u]*s[u]<0)cut+=Math.abs(h[u]);for(let v=u+1;v<m;v++){q+=W[u][v]*s[u]*s[v];if(s[u]!==s[v])cut+=W[u][v]}}
const v=act.filter(f=>f.every(([u,b])=>(mask>>u&1)===b)).length;ck(q===4*v);ck(q===C+totalW-2*cut);ck(valid(graph));ck(vac(graph)===oldh+z+v);
out.assignments++;out.cut_identities++;out.literal_checks++;mn=Math.min(mn,v);if(pairs.every(([u,w])=>s[u]!==s[w]))pm=Math.min(pm,v);
}
ck(mn<=pm);out.masks++;if(mn<pm){out.strict_phase_improvements++;if(!out.first)out.first={n,graph:g.toString(16),i,T,m,minimum:mn,phase_minimum:pm}}
const cost=K-pop(T)+m+z;best=Math.min(best,cost+mn);phasebest=Math.min(phasebest,cost+pm)
}
ck(best<=phasebest);if(best<phasebest)out.strict_price_improvements++;
}}
return out;
}
console.log(JSON.stringify(replay(),null,2));
