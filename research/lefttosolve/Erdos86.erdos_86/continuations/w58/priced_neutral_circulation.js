"use strict";
function replay(){
const o={schema:1,graphs:{},rows:0,networks:0,fair_stationary:0,neutral_label_stationary:0,nonstationary_labels:0,neutral_masks:0,label_checks:0,component_balances:0,local_flow_cut_checks:0,scc_divergences:0,bridge_checks:0,nonzero_signed_arcs:0,nonzero_signed_masks:0};
const ck=(x,s)=>{if(!x)throw Error(s)},pc=x=>{let c=0;while(x){x&=x-1;c++}return c};let seed=583231;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
for(let n=2;n<=4;n++){const N=1<<n,m=n-1,E=[],ix=new Map(),F=[];
for(let x=0;x<N;x++)for(let j=0;j<n;j++)if(!(x>>j&1)){ix.set(x*n+j,E.length);E.push([x,j])}
const eid=(x,j)=>ix.get((x&~(1<<j))*n+j),bit=e=>1n<<BigInt(e),has=(g,e)=>!!(g&bit(e));
for(let x=0;x<N;x++)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)if(!(x&(1<<j|1<<k)))F.push({x,j,k,e:[eid(x,j),eid(x^(1<<k),j),eid(x,k),eid(x^(1<<j),k)]});
const fm=F.map(f=>f.e.reduce((s,e)=>s|bit(e),0n)),valid=g=>fm.every(f=>(f&g)!==f),gs=[];
if(n<=3){for(let g=0n;g<1n<<BigInt(E.length);g++)if(valid(g))gs.push(g)}else for(let t=0;t<96;t++){let g=0n,a=E.map((_,e)=>e);for(let j=a.length-1;j>0;j--){let k=rnd()%(j+1);[a[j],a[k]]=[a[k],a[j]]}for(const e of a)if(valid(g|bit(e))&&(t%3===0||rnd()%5!==0))g|=bit(e);gs.push(g)}
o.graphs[n]=gs.length;
for(const g of gs)for(let i=0;i<n;i++){
o.rows++;const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),L=[],Z=[],copy=new Map();let odd=0,T0=0;
for(let u=0;u<K;u++){if(pc(sites[u])%2)odd|=1<<u;if(has(g,eid(sites[u],i)))T0|=1<<u}
for(const x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),u=si.get(x),v=si.get(x^(1<<j)),p=pc(x)%2;if(odd>>u&1)[u,v]=[v,u];if(has(g,a)&&has(g,b)){let l=L.length;L.push({u,v,p,j,s:[0,0],copies:[a,b]});copy.set(a,l);copy.set(b,l)}else if(!has(g,a)&&!has(g,b))Z.push([u,v])}
let pairs=[],empty0=0;for(const f of F)if(f.j!==i&&f.k!==i){let a=f.e.filter(e=>has(g,e)),layer=f.x>>i&1;if(!a.length)empty0++;if(a.length===1&&copy.has(a[0]))L[copy.get(a[0])].s[layer]++;if(a.length===2&&copy.has(a[0])&&copy.has(a[1])&&E[a[0]][1]===E[a[1]][1]){let u=copy.get(a[0]),v=copy.get(a[1]);ck(L[u].p!==L[v].p,"pair parity");pairs.push({u,v,layer})}}
let rec=[];for(let T=0;T<1<<K;T++){let D=0,z=0,s=0;for(let l=0;l<L.length;l++){let {u,v}=L[l];if((T>>u&1)&&(T>>v&1)){D|=1<<l;s+=L[l].s[0]+L[l].s[1]}}for(const [u,v] of Z)if(!(T>>u&1)&&!(T>>v&1))z++;rec.push({D,z,s,base:K-pc(T)+pc(D)})}
for(const num of [1,2,4]){o.networks++;let den=4*m,vals=rec.map(a=>2*den*a.base+num*(2*a.z+a.s)),best=Math.min(...vals);if(vals[T0]!==best)continue;o.fair_stationary++;
let mins=vals.map((v,t)=>v===best?t:-1).filter(t=>t>=0),P=mins.reduce((s,t)=>s|rec[t].D,0);
let d=Array(K).fill(0);for(let l=0;l<L.length;l++)if(P>>l&1){let {u,v}=L[l];d[u]++;d[v]++}ck(Math.max(...d)<=1,"union matching");
let minStationary=true,checks=[];
for(const T of mins){let D=rec[T].D,ls=L.map((_,l)=>l).filter(l=>D>>l&1),a=ls.map(l=>L[l]),index=new Map(ls.map((l,k)=>[l,k])),ps=pairs.filter(q=>(D>>q.u&1)&&(D>>q.v&1)),h=a.map(l=>l.s[1-l.p]-l.s[l.p]),base=a.reduce((s,l)=>s+l.s[l.p],0);let costs=[];
for(let Q=0;Q<1<<ls.length;Q++){let labels=a.map((l,k)=>l.p^(Q>>k&1)),c=a.reduce((s,l,k)=>s+l.s[labels[k]],0);for(const q of ps)if(labels[index.get(q.u)]===q.layer&&labels[index.get(q.v)]===q.layer)c++;
let G=g;for(let u=0;u<K;u++){let e=bit(eid(sites[u],i));G=T>>u&1?G|e:G&~e}for(let k=0;k<a.length;k++)G&=~bit(a[k].copies[labels[k]]);
ck(valid(G),"literal valid");ck(fm.filter(f=>(f&G)===0n).length===empty0+rec[T].z+c,"literal vacancy");o.label_checks++;
let raw=2*den*rec[T].base+2*num*(rec[T].z+c);if(raw<best)minStationary=false;
let cut=0;for(const q of ps){let u=index.get(q.u),v=index.get(q.v);if(a[u].p===q.layer)[u,v]=[v,u];if((Q>>u&1)&&!(Q>>v&1))cut++}let demand=h.reduce((s,v,k)=>s+((Q>>k&1)?v:0),0);ck(c-base===demand+cut,"directed cut identity");costs.push({demand,cut,c});
}checks.push({ls,a,ps,h,base,costs})}
if(!minStationary){o.nonstationary_labels++;continue}o.neutral_label_stationary++;
let roots=L.map((_,l)=>l);const root=l=>{while(roots[l]!==l)l=roots[l];return l};for(const q of pairs)if((P>>q.u&1)&&(P>>q.v&1))roots[root(q.u)]=root(q.v);
let groups=new Map();for(let l=0;l<L.length;l++)if(P>>l&1){let v=root(l);if(!groups.has(v))groups.set(v,[]);groups.get(v).push(l)}
let signatures=sites.map((_,u)=>mins.map(t=>((t^odd)>>u)&1).join(""));let cls=[...new Set(signatures)];let classOf=signatures.map(s=>cls.indexOf(s));
for(let k=0;k<mins.length;k++){const T=mins[k],D=rec[T].D,{ls,a,h,base,costs}=checks[k];o.neutral_masks++;ck(2*base===rec[T].s,"neutral baseline");if(h.some(x=>x))o.nonzero_signed_masks++;
for(const c of costs){ck(c.demand+c.cut>=0,"local flow cut");o.local_flow_cut_checks++}
for(const group of groups.values()){let sum=0;for(const l of group)if(D>>l&1)sum+=L[l].s[1-L[l].p]-L[l].s[L[l].p];ck(sum===0,"component phase");o.component_balances++}
for(let l=0;l<L.length;l++)if(P>>l&1){let {u,v}=L[l],X=T^odd;ck(!(!(X>>u&1)&&(X>>v&1)),"reverse crossing")}
}
for(const group of groups.values()){let div=Array(cls.length).fill(0);for(const l of group){let {u,v,p,s}=L[l],a=classOf[u],b=classOf[v],w=s[1-p]-s[p];ck(a!==b,"distinct classes");div[a]+=w;div[b]-=w;if(w)o.nonzero_signed_arcs++}
for(const d of div){ck(d===0,"SCC divergence");o.scc_divergences++}
for(const l of group){let {u,v,p,s}=L[l],a=classOf[u],b=classOf[v],seen=new Set([a]),q=[a];for(let k=0;k<q.length;k++)for(const e of group)if(e!==l){let x=classOf[L[e].u],y=classOf[L[e].v];if(y===q[k])[x,y]=[y,x];if(x===q[k]&&!seen.has(y)){seen.add(y);q.push(y)}}if(!seen.has(b)){ck(s[1-p]===s[p],"bridge weight");o.bridge_checks++}}
}
}
}
}
return o;
}
console.log(JSON.stringify(replay(),null,2));
