"use strict";
function replay(){
const o={schema:1,graphs:{},networks:0,cut_residual_identities:0,families:0,local_debt_checks:0,matching_checks:0,degree_checks:0,strict_union_debt:0,positive_trim:0,max_family:0};
const ck=(x,s)=>{if(!x)throw Error(s||"assertion")},pc=x=>{let c=0;while(x){x&=x-1;c++}return c};let seed=581231;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
for(let n=2;n<=4;n++){let N=1<<n,m=n-1,E=[],ix=new Map(),F=[];
for(let x=0;x<N;x++)for(let j=0;j<n;j++)if(!(x>>j&1)){ix.set(x*n+j,E.length);E.push([x,j])}
const eid=(x,j)=>ix.get((x&~(1<<j))*n+j),bit=e=>1n<<BigInt(e),has=(g,e)=>!!(g&bit(e));
for(let x=0;x<N;x++)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)if(!(x&(1<<j|1<<k)))F.push({j,k,e:[eid(x,j),eid(x^(1<<k),j),eid(x,k),eid(x^(1<<j),k)]});
const fm=F.map(f=>f.e.reduce((s,e)=>s|bit(e),0n)),valid=g=>fm.every(f=>(f&g)!==f),gs=[];
if(n<=3){for(let g=0n;g<1n<<BigInt(E.length);g++)if(valid(g))gs.push(g)}else for(let t=0;t<32;t++){let g=0n,a=E.map((_,e)=>e);for(let j=a.length-1;j>0;j--){let k=rnd()%(j+1);[a[j],a[k]]=[a[k],a[j]]}for(const e of a)if(valid(g|bit(e))&&(t%2===0||rnd()%5!==0))g|=bit(e);gs.push(g)}
o.graphs[n]=gs.length;
for(const g of gs)for(let i=0;i<n;i++){const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),L=[],Z=[],copy=new Map();let odd=0;
for(let u=0;u<K;u++)if(pc(sites[u])%2)odd|=1<<u;
for(const x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),u=si.get(x),v=si.get(x^(1<<j));if(odd>>u&1)[u,v]=[v,u];if(has(g,a)&&has(g,b)){let l=L.length;L.push({u,v,s:0});copy.set(a,l);copy.set(b,l)}else if(!has(g,a)&&!has(g,b))Z.push([u,v])}
for(const f of F)if(f.j!==i&&f.k!==i){let a=f.e.filter(e=>has(g,e));if(a.length===1&&copy.has(a[0]))L[copy.get(a[0])].s++}
let rec=[];for(let T=0;T<1<<K;T++){let D=0,z=0;for(let l=0;l<L.length;l++){let {u,v}=L[l];if((T>>u&1)&&(T>>v&1))D|=1<<l}for(const [u,v] of Z)if(!(T>>u&1)&&!(T>>v&1))z++;rec.push({D,z,base:K-pc(T)+pc(D)})}
const deg=D=>{let d=Array(K).fill(0);for(let l=0;l<L.length;l++)if(D>>l&1){d[L[l].u]++;d[L[l].v]++}return d};
for(const num of [0,1,4,8,24]){const den=4*m,B=2*den,S=K,H=K+1,V=K+2,r=Math.floor((den+num*m)/(den+num)),gamma=2*((den+num)*(r+1)-den-num*m);ck(gamma>0);
let mat=Array.from({length:V},()=>Array(V).fill(0));for(let u=0;u<K;u++)if(odd>>u&1)mat[u][H]+=B;else mat[S][u]+=B;
for(const l of L)mat[l.u][l.v]+=B+num*l.s;for(const [u,v] of Z)mat[v][u]+=2*num;
let flow=0;while(true){let prev=Array(V).fill(-1),q=[S];prev[S]=S;for(let k=0;k<q.length&&prev[H]<0;k++){let u=q[k];for(let v=0;v<V;v++)if(prev[v]<0&&mat[u][v]>0){prev[v]=u;q.push(v)}}if(prev[H]<0)break;let a=Infinity;for(let v=H;v!==S;v=prev[v])a=Math.min(a,mat[prev[v]][v]);for(let v=H;v!==S;v=prev[v]){mat[prev[v]][v]-=a;mat[v][prev[v]]+=a}flow+=a}
let A=[];for(let u=0;u<V;u++)for(let v=0;v<V;v++)if(mat[u][v]>0)A.push([u,v,mat[u][v]]);
const cross=(X,u,v)=>!!((X>>u&1)&&!(X>>v&1));
let cost=rec.map(a=>{let c=0;for(let l=0;l<L.length;l++)if(a.D>>l&1)c+=L[l].s;return B*a.base+num*(2*a.z+c)}),best=Math.min(...cost);ck(flow===best,"flow");
let gaps=cost.map(c=>c-best),src=T=>(T^odd)|(1<<S);for(let T=0;T<rec.length;T++){let X=src(T);ck(A.reduce((s,[u,v,c])=>s+(cross(X,u,v)?c:0),0)===gaps[T],"residual");o.cut_residual_identities++}o.networks++;
let order=cost.map((v,T)=>[v,T]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(a=>a[1]),mins=order.filter(T=>gaps[T]===0);
let families=[mins,order.slice(0,Math.min(8,order.length)),order.slice(0,Math.min(16,order.length)),Array.from({length:5},()=>rnd()%rec.length),Array.from({length:12},()=>order[rnd()%Math.min(16,order.length)])];
if(n<=3)families.push(order);
for(const fam of families){o.families++;o.max_family=Math.max(o.max_family,fam.length);
let P=0,sum=0;for(const T of fam){P|=rec[T].D;sum+=gaps[T]}
let R=A.filter(([u,v])=>fam.some(T=>cross(src(T),u,v))),mass=R.reduce((s,a)=>s+a[2],0);ck(mass<=sum,"union");if(mass<sum)o.strict_union_debt++;
let ds=deg(P),ex=0;
for(let u=0;u<K;u++)if(ds[u]>r){let incident=0;for(let l=0;l<L.length;l++)if((P>>l&1)&&(L[l].u===u||L[l].v===u))incident|=1<<l;
let W=fam.filter(T=>rec[T].D&incident).map(src),X=W.reduce((a,b)=>odd>>u&1?a|b:a&b),T=(X&((1<<K)-1))^odd;ck((rec[T].D&incident)===incident,"witness");ck(A.every(([a,b])=>!cross(X,a,b)||R.some(([c,d])=>a===c&&b===d)),"closure");
let T1=T&~(1<<u);ck(T1!==T,"selected");
let load=R.reduce((s,[a,b,c])=>s+(a===u||b===u?c:0),0),gain=cost[T]-cost[T1];ck(gain>=gamma*(ds[u]-r)&&gain<=load,"local debt");ex+=ds[u]-r;o.local_debt_checks++}
ck(gamma*ex<=2*mass,"aggregate");let Q=P,d=deg(Q),removed=0;while(Math.max(...d)>r){let u=d.findIndex(x=>x>r),l=L.findIndex((a,l)=>(Q>>l&1)&&(a.u===u||a.v===u));Q&=~(1<<l);removed++;d=deg(Q)}
ck(removed<=ex&&gamma*removed<=2*mass,"trim");o.degree_checks++;if(removed)o.positive_trim++;if(r===1){ck(Math.max(...d)<=1,"matching");o.matching_checks++}
}
}
}
}
return o;
}
console.log(JSON.stringify(replay(),null,2));
