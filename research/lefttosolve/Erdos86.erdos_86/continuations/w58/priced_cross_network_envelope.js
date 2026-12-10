"use strict";
function replay(){
const ck=(x,s)=>{if(!x)throw Error(s)},pc=x=>{let z=0;while(x){x&=x-1;z++}return z};let seed=582953;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
const o={schema:1,graphs:{},families:0,networks:0,cut_checks:0,saturation_checks:0,single_edit_bounds:0,local_envelope_checks:0,aggregate_checks:0,positive_trims:0,cycle_obstructions:[]};
function maxflow(V,S,H,A,cap){let adj=Array.from({length:V},()=>[]),R=[],orig=[];for(let e=0;e<A.length;e++){let [u,v]=A[e],j=R.length;orig.push(j);R.push({u,v,c:cap[e]},{u:v,v:u,c:0});adj[u].push(j);adj[v].push(j+1)}let val=0;while(true){let prev=Array(V).fill(-1),q=[S];prev[S]=-2;for(let k=0;k<q.length&&prev[H]<0;k++)for(const e of adj[q[k]])if(R[e].c&&prev[R[e].v]===-1){prev[R[e].v]=e;q.push(R[e].v)}if(prev[H]===-1)break;let a=Infinity;for(let v=H;v!==S;v=R[prev[v]].u)a=Math.min(a,R[prev[v]].c);for(let v=H;v!==S;v=R[prev[v]].u){let e=prev[v];R[e].c-=a;R[e^1].c+=a}val+=a}return {val,f:orig.map(e=>R[e^1].c)}}
for(let n=2;n<=4;n++){let N=1<<n,m=n-1,E=[],ix=new Map(),F=[];for(let x=0;x<N;x++)for(let j=0;j<n;j++)if(!(x>>j&1)){ix.set(x*n+j,E.length);E.push([x,j])}const eid=(x,j)=>ix.get((x&~(1<<j))*n+j),bit=e=>1n<<BigInt(e),has=(g,e)=>!!(g&bit(e));
for(let x=0;x<N;x++)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)if(!(x&(1<<j|1<<k)))F.push({j,k,e:[eid(x,j),eid(x^(1<<k),j),eid(x,k),eid(x^(1<<j),k)]});const fm=F.map(f=>f.e.reduce((s,e)=>s|bit(e),0n)),valid=g=>fm.every(f=>(f&g)!==f),gs=[];if(n<=3){for(let g=0n;g<1n<<BigInt(E.length);g++)if(valid(g))gs.push(g)}else for(let t=0;t<24;t++){let g=0n,a=E.map((_,e)=>e);for(let j=a.length-1;j>0;j--){let k=rnd()%(j+1);[a[j],a[k]]=[a[k],a[j]]}for(const e of a)if(valid(g|bit(e))&&(t%2===0||rnd()%5!==0))g|=bit(e);gs.push(g)}o.graphs[n]=gs.length;
for(let i=0;i<n;i++){let sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),S=K,H=K+1,V=K+2,odd=0,A=[],L=[];for(let u=0;u<K;u++){if(pc(sites[u])%2)odd|=1<<u;A.push(odd>>u&1?[u,H]:[S,u])}
for(const x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),u=si.get(x),v=si.get(x^(1<<j));if(odd>>u&1)[u,v]=[v,u];let k=A.length;A.push([u,v],[v,u]);L.push({u,v,a,b,k})}
const X=T=>(T^odd)|(1<<S),cross=(x,u,v)=>!!((x>>u&1)&&!(x>>v&1));
function net(g,num){let B=8*m,c=Array(A.length).fill(0),z=[],dbl=[],copy=new Map(),sc=Array(L.length).fill(0);for(let u=0;u<K;u++)c[u]=B;for(let l=0;l<L.length;l++){let {a,b,k}=L[l],q=has(g,a),w=has(g,b);z[l]=!q&&!w;dbl[l]=q&&w;if(dbl[l]){copy.set(a,l);copy.set(b,l)}}
for(const face of F)if(face.j!==i&&face.k!==i){let a=face.e.filter(e=>has(g,e));if(a.length===1&&copy.has(a[0]))sc[copy.get(a[0])]++}
for(let l=0;l<L.length;l++){let k=L[l].k;if(dbl[l])c[k]=B+num*sc[l];if(z[l])c[k+1]=2*num}
let f=maxflow(V,S,H,A,c),best=Infinity,mins=[],P=new Set();for(let T=0;T<1<<K;T++){let x=X(T),v=A.reduce((s,[u,w],e)=>s+(cross(x,u,w)?c[e]:0),0);if(v<best){best=v;mins=[T]}else if(v===best)mins.push(T);o.cut_checks++}
ck(best===f.val,"flow");for(const T of mins)for(let l=0;l<L.length;l++){let {u,v,k}=L[l];if(dbl[l]&&(T>>u&1)&&(T>>v&1)){ck(f.f[k]===c[k]&&c[k]>=B,"saturation");P.add(l);o.saturation_checks++}}
o.networks++;return {c,z,dbl,P,f:f.f,B}}
const horiz=E.map((a,e)=>a[1]!==i?e:-1).filter(e=>e>=0);
for(const g of gs){let edits=horiz.filter(e=>valid(g^bit(e)));if(n===4)edits=edits.filter((_,k)=>k%3===0).slice(0,4);
for(const num of [0,1,4]){let ns=[net(g,num),...edits.map(e=>net(g^bit(e),num))],a=ns[0],B=a.B,mu=2*num,r=Math.floor((B+mu*m)/(B+mu)),gamma=(B+mu)*(r+1)-B-mu*m;ck(gamma>0,"gamma");
for(const v of ns.slice(1)){let diff=v.c.reduce((s,x,e)=>s+Math.abs(x-a.c[e]),0);ck(diff<=B+mu*(m-1),"physical edit Lipschitz");o.single_edit_bounds++}
let P=[...new Set(ns.flatMap(v=>[...v.P]))],d=Array(K).fill(0),zz=Array(K).fill(0),eu=Array(K).fill(0),sum=0,zcount=0;for(const l of P){let {u,v,k}=L[l],inc=Math.max(...ns.map(v=>v.f[k]))-a.f[k];ck(inc>=0,"reference");d[u]++;d[v]++;eu[u]+=inc;eu[v]+=inc;sum+=inc;if(a.z[l]){zz[u]++;zz[v]++;zcount++}}
let ex=0;for(let u=0;u<K;u++){ck((B+mu)*d[u]-B-mu*m<=eu[u]+mu*zz[u],"local envelope");ex+=Math.max(0,d[u]-r);o.local_envelope_checks++}
ck(gamma*ex<=2*(sum+mu*zcount),"aggregate");let dd=d.slice(),removed=0,remain=P.slice();while(Math.max(...dd)>r){let u=dd.findIndex(x=>x>r),k=remain.findIndex(l=>L[l].u===u||L[l].v===u),l=remain.splice(k,1)[0];dd[L[l].u]--;dd[L[l].v]--;removed++}ck(removed<=ex&&gamma*removed<=2*(sum+mu*zcount),"trim");if(removed)o.positive_trims++;o.families++;o.aggregate_checks++
}
}
}
}
for(let m=2;m<=10;m++){let K=1<<m,cyc=Array.from({length:K},(_,j)=>j^(j>>1)),edge=(a,b)=>[Math.min(a,b),Math.max(a,b)].join(",");ck(new Set(cyc).size===K&&cyc.every((v,j)=>pc(v^cyc[(j+1)%K])===1),"Gray cycle");let Ps=[];
for(const start of [0,1]){let path=Array.from({length:K},(_,j)=>cyc[(start+j)%K]),P=new Set();for(let q=0;q<K/2;q++){let t=new Set();for(let j=0;j<K/2;j++){if(j<=q)t.add(path[2*j]);if(j>=q)t.add(path[2*j+1])}let conf=[];for(let j=0;j<K-1;j++)if(t.has(path[j])&&t.has(path[j+1]))conf.push(edge(path[j],path[j+1]));ck(t.size===K/2+1&&conf.length===1&&K-t.size+conf.length===K/2,"path witness");P.add(conf[0])}Ps.push(P)}
ck(Ps[0].size===K/2&&Ps[1].size===K/2&&new Set([...Ps[0],...Ps[1]]).size===K,"alternating support");o.cycle_obstructions.push({m,sites:K,physical_edits:4,union:K,minimum_discard:K/2})}
return o
}
console.log(JSON.stringify(replay(),null,2));
