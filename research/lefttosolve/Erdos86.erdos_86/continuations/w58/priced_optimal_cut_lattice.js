"use strict";
function replay(){
const o={graphs:{},networks:0,minima:0,lattice_pairs:0,union_checks:0,reverse_checks:0,near_families:0,trim_steps:0,phase_balances:0},ck=(x)=>{if(!x)throw Error("replay assertion")},pc=x=>{let c=0;while(x){x&=x-1;c++}return c};let seed=31799;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
for(let n=2;n<=4;n++){let N=1<<n,m=n-1,E=[],ix=new Map(),F=[];
for(let x=0;x<N;x++)for(let j=0;j<n;j++)if(!(x>>j&1)){ix.set(x*n+j,E.length);E.push([x,j])}
const eid=(x,j)=>ix.get((x&~(1<<j))*n+j),bit=e=>1n<<BigInt(e),has=(g,e)=>!!(g&bit(e));
for(let x=0;x<N;x++)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)if(!(x&(1<<j|1<<k)))F.push({j,k,e:[eid(x,j),eid(x^(1<<k),j),eid(x,k),eid(x^(1<<j),k)]});
const fm=F.map(f=>f.e.reduce((s,e)=>s|bit(e),0n)),valid=g=>fm.every(f=>(f&g)!==f),gs=[];
if(n<=3){for(let g=0n;g<1n<<BigInt(E.length);g++)if(valid(g))gs.push(g)}else for(let t=0;t<24;t++){let g=0n,a=E.map((_,e)=>e);for(let j=a.length-1;j>0;j--){let k=rnd()%(j+1);[a[j],a[k]]=[a[k],a[j]]}for(const e of a)if(valid(g|bit(e))&&(t%2===0||rnd()%5!==0))g|=bit(e);gs.push(g)}
o.graphs[n]=gs.length;
for(const g of gs)for(let i=0;i<n;i++){const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),L=[],Z=[],copy=new Map();let odd=0,T0=0;
for(let u=0;u<K;u++){if(pc(sites[u])%2)odd|=1<<u;if(has(g,eid(sites[u],i)))T0|=1<<u}
for(const x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),u=si.get(x),v=si.get(x^(1<<j));if(has(g,a)&&has(g,b)){let l=L.length;L.push({u,v,j,p:pc(x)%2,s:[0,0]});copy.set(a,[l,0]);copy.set(b,[l,1])}else if(!has(g,a)&&!has(g,b))Z.push([u,v])}
for(const f of F)if(f.j!==i&&f.k!==i){let a=f.e.filter(e=>has(g,e));if(a.length===1&&copy.has(a[0])){let [l,b]=copy.get(a[0]);L[l].s[b]++}}
let rec=[];for(let T=0;T<1<<K;T++){let D=0,z=0;for(let l=0;l<L.length;l++){let {u,v}=L[l];if((T>>u&1)&&(T>>v&1))D|=1<<l}for(const [u,v] of Z)if(!(T>>u&1)&&!(T>>v&1))z++;rec.push({D,z,base:K-pc(T)+pc(D)})}
const deg=D=>{let d=Array(K).fill(0);for(let l=0;l<L.length;l++)if(D>>l&1){d[L[l].u]++;d[L[l].v]++}return d},phases=Array.from({length:1<<m},(_,k)=>(k&((1<<i)-1))|((k>>i)<<(i+1))),den=4*m;
for(const num of [0,1,2,4,8]){let r=Math.floor((den+num*m)/(den+num)),kap=den-num*(m-2),mins=[],fair=[];
for(const ph of [-1,...phases]){let charges=L.map(l=>ph===-1?l.s[0]+l.s[1]:2*l.s[l.p^(ph>>l.j&1)]),cost=rec.map(a=>{let c=0;for(let l=0;l<L.length;l++)if(a.D>>l&1)c+=charges[l];return 2*den*a.base+num*(2*a.z+c)}),best=Math.min(...cost),opt=cost.map((v,T)=>v===best?T:-1).filter(T=>T>=0);mins.push(best);if(ph===-1)fair=opt;
let U=0;for(const T of opt){U|=rec[T].D;o.minima++}ck(Math.max(...deg(U))<=r);o.union_checks++;o.networks++;
for(let a=0;a<opt.length;a++)for(let b=a;b<opt.length;b++){let A=opt[a],B=opt[b],X=A^odd,Y=B^odd,M=(X&Y)^odd,J=(X|Y)^odd;ck(cost[M]===best&&cost[J]===best);o.lattice_pairs++;for(let l=0;l<L.length;l++)if(rec[A].D>>l&1){let {u,v}=L[l];ck((B>>u&1)||(B>>v&1));o.reverse_checks++}if(num>0)for(const [u,v] of Z)if(!(A>>u&1)&&!(A>>v&1)){ck(!((B>>u&1)&&(B>>v&1)));o.reverse_checks++}}
if(kap>0&&ph===-1){let ord=cost.map((v,T)=>[v,T]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);for(let t=0;t<3;t++){let fam=[ord[rnd()%Math.min(8,ord.length)][1],ord[rnd()%Math.min(8,ord.length)][1],t===0?opt[0]:rnd()%rec.length],q=fam.length,U=0,R=0,sum=0;
const trim=T=>{let init=T,d=deg(rec[T].D);while(Math.max(...d)>1){let u=d.findIndex(x=>x>1),next=T&~(1<<u);ck(cost[T]-cost[next]>=2*kap*(d[u]-1));T=next;d=deg(rec[T].D);o.trim_steps++}let lost=rec[init].D&~rec[T].D;ck(kap*pc(lost)<=cost[init]-best);R|=lost};
for(const A of fam){U|=rec[A].D;sum+=cost[A]-best;trim(A)}for(let a=0;a<q;a++)for(let b=a+1;b<q;b++){let X=fam[a]^odd,Y=fam[b]^odd,M=(X&Y)^odd,J=(X|Y)^odd;ck(cost[M]+cost[J]<=cost[fam[a]]+cost[fam[b]]);trim(M);trim(J)}ck(Math.max(...deg(U&~R))<=1);ck(kap*pc(U&R)<=q*sum);o.near_families++}}
}
if(num>0&&num<=4&&mins.every(v=>v===2*den*rec[T0].base+2*num*rec[T0].z))for(const T of fair){let bal=Array(n).fill(0);for(let l=0;l<L.length;l++)if(rec[T].D>>l&1){let a=L[l];bal[a.j]+=a.s[a.p]-a.s[1-a.p]}ck(bal.every(x=>x===0));o.phase_balances++}
}
}
}
return o;
}
console.log(JSON.stringify(replay(),null,2));
