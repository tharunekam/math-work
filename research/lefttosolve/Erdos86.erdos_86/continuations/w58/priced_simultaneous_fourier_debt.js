"use strict";
function replay(){
const pc=x=>{let c=0;while(x){x&=x-1;c++}return c},ck=(x,s)=>{if(!x)throw Error(s)},o={schema:1,graphs:{},rows:0,stationary:0,families:0,matching_families:0,closure_checks:0,phase_cubes:0,phase_failures:0,flow_checks:0,cut_identities:0,vector_arcs:0,quotient_bounds:0,nonzero_signed_supports:0,positive_vector_debt:0,neutral_bounds:0,max_components:0};let seed=582736;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
function maxflow(V,S,H,A,cap){
let adj=Array.from({length:V},()=>[]),R=[],orig=[];
for(let i=0;i<A.length;i++){let [u,v]=A[i],e=R.length;orig.push(e);R.push({u,v,c:cap[i]},{u:v,v:u,c:0});adj[u].push(e);adj[v].push(e+1)}
let val=0;while(true){let prev=Array(V).fill(-1),q=[S];prev[S]=-2;for(let j=0;j<q.length&&prev[H]===-1;j++)for(const e of adj[q[j]])if(R[e].c&&prev[R[e].v]===-1){prev[R[e].v]=e;q.push(R[e].v)}if(prev[H]===-1)break;let a=Infinity;for(let v=H;v!==S;v=R[prev[v]].u)a=Math.min(a,R[prev[v]].c);for(let v=H;v!==S;v=R[prev[v]].u){let e=prev[v];R[e].c-=a;R[e^1].c+=a}val+=a}return {val,f:orig.map(e=>R[e^1].c)}
}
for(let n=2;n<=4;n++){let N=1<<n,m=n-1,E=[],ix=new Map(),F=[];
for(let x=0;x<N;x++)for(let j=0;j<n;j++)if(!(x>>j&1)){ix.set(x*n+j,E.length);E.push([x,j])}
const eid=(x,j)=>ix.get((x&~(1<<j))*n+j),bit=e=>1n<<BigInt(e),has=(g,e)=>!!(g&bit(e));
for(let x=0;x<N;x++)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)if(!(x&(1<<j|1<<k)))F.push({x,j,k,e:[eid(x,j),eid(x^(1<<k),j),eid(x,k),eid(x^(1<<j),k)]});
const fm=F.map(f=>f.e.reduce((s,e)=>s|bit(e),0n)),valid=g=>fm.every(f=>(f&g)!==f),gs=[];
if(n<=3){for(let g=0n;g<1n<<BigInt(E.length);g++)if(valid(g))gs.push(g)}else for(let t=0;t<96;t++){let g=0n,a=E.map((_,e)=>e);for(let j=a.length-1;j>0;j--){let k=rnd()%(j+1);[a[j],a[k]]=[a[k],a[j]]}for(const e of a)if(valid(g|bit(e))&&(t%2===0||rnd()%5!==0))g|=bit(e);gs.push(g)}
o.graphs[n]=gs.length;
for(const g of gs)for(let i=0;i<n;i++){o.rows++;const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),L=[],Z=[],copy=new Map();let odd=0,T0=0;
for(let u=0;u<K;u++){if(pc(sites[u])%2)odd|=1<<u;if(has(g,eid(sites[u],i)))T0|=1<<u}
for(const x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),u=si.get(x),v=si.get(x^(1<<j)),p=pc(x)%2;if(odd>>u&1)[u,v]=[v,u];if(has(g,a)&&has(g,b)){let l=L.length;L.push({u,v,p,s:[0,0]});copy.set(a,l);copy.set(b,l)}else if(!has(g,a)&&!has(g,b))Z.push([u,v])}
let pairs=[];for(const f of F)if(f.j!==i&&f.k!==i){let a=f.e.filter(e=>has(g,e)),layer=f.x>>i&1;if(a.length===1&&copy.has(a[0]))L[copy.get(a[0])].s[layer]++;if(a.length===2&&a.every(e=>copy.has(e))&&E[a[0]][1]===E[a[1]][1])pairs.push([copy.get(a[0]),copy.get(a[1]),layer])}
let rec=[];for(let T=0;T<1<<K;T++){let D=0,z=0,s=0;for(let l=0;l<L.length;l++){let {u,v}=L[l];if((T>>u&1)&&(T>>v&1)){D|=1<<l;s+=L[l].s[0]+L[l].s[1]}}for(const [u,v] of Z)if(!(T>>u&1)&&!(T>>v&1))z++;rec.push({D,z,s,base:K-pc(T)+pc(D)})}
const S=K,H=K+1,V=K+2,src=T=>(T^odd)|(1<<S),cross=(X,u,v)=>!!((X>>u&1)&&!(X>>v&1));
for(const num of [1,4]){let B=8*m,vals=rec.map(a=>B*a.base+num*(2*a.z+a.s)),best=Math.min(...vals);if(vals[T0]!==best)continue;o.stationary++;
let order=vals.map((v,T)=>T).sort((a,b)=>vals[a]-vals[b]||a-b),mins=order.filter(T=>vals[T]===best),families=[mins,[T0,order[rnd()%order.length]],[T0,...order.slice(0,8)],[T0,...Array.from({length:3},()=>rnd()%rec.length)]];
for(let fam of families){o.families++;fam=[...new Set(fam)];let P=fam.reduce((s,T)=>s|rec[T].D,0),d=Array(K).fill(0);for(let l=0;l<L.length;l++)if(P>>l&1){d[L[l].u]++;d[L[l].v]++}if(Math.max(...d)>1)continue;o.matching_families++;
let root=L.map((_,l)=>l);const rt=l=>{while(root[l]!==l)l=root[l];return l};for(const [u,v] of pairs)if((P>>u&1)&&(P>>v&1))root[rt(u)]=rt(v);let groups=[...new Set(L.map((_,l)=>P>>l&1?rt(l):-1).filter(l=>l>=0))];
let sig=Array.from({length:V},(_,u)=>fam.map(T=>(src(T)>>u)&1).join("")),cl=[...new Set(sig)],cls=sig.map(s=>cl.indexOf(s)),A=[],c=[],arcL=[];
const add=(u,v,w,l=-1)=>{A.push([u,v]);c.push(w);arcL.push(l)};
for(let u=0;u<K;u++)if(odd>>u&1)add(u,H,B);else add(S,u,B);for(let l=0;l<L.length;l++)add(L[l].u,L[l].v,B+num*(L[l].s[0]+L[l].s[1]),l);for(const [u,v] of Z)add(v,u,2*num);
let big=c.reduce((s,x)=>s+x,0)+1,normal=A.length;for(let u=0;u<V;u++)for(let v=0;v<V;v++)if(u!==v&&fam.every(T=>!cross(src(T),u,v)))add(u,v,big);
let closed=new Set(fam.map(src));let change=true;while(change){change=false;let a=[...closed];for(let x of a)for(let y of a)for(let z of [x&y,x|y])if(!closed.has(z)){closed.add(z);change=true}}
let legal=[];for(let T=0;T<rec.length;T++){let X=src(T),ok=A.slice(normal).every(([u,v])=>!cross(X,u,v));ck(ok===closed.has(X),"lattice representation");if(ok){ck((rec[T].D&~P)===0,"support");legal.push(T)}o.closure_checks++}
let q=groups.length,Q=1<<q; o.max_components=Math.max(o.max_components,q);
let flows=[],deltas=[];for(let a=0;a<Q;a++){let delta=arcL.map(l=>l>=0&&(P>>l&1)?num*((a>>groups.indexOf(rt(l))&1)?1:-1)*(L[l].s[1-L[l].p]-L[l].s[L[l].p]):0),cap=c.map((x,e)=>x+delta[e]);let f=maxflow(V,S,H,A,cap),mn=Infinity;for(const T of legal){let X=src(T),v=0;for(let e=0;e<normal;e++)if(cross(X,...A[e]))v+=cap[e];mn=Math.min(mn,v)}ck(f.val===mn,"phase flow");o.flow_checks++;flows.push(f);deltas.push(delta)}
o.phase_cubes++;if(flows.some(f=>f.val!==best)){o.phase_failures++;continue}
let avg=A.map((_,e)=>flows.reduce((s,f)=>s+f.f[e],0)),gs=Array.from({length:q},(_,j)=>A.map((_,e)=>flows.reduce((s,f,a)=>s+((a>>j&1)?1:-1)*f.f[e],0))),ds=Array.from({length:q},(_,j)=>A.map((_,e)=>deltas.reduce((s,d,a)=>s+((a>>j&1)?1:-1)*d[e],0)));
let M=0,selected=0,errInf=0,div=Array.from({length:q},()=>Array(cl.length).fill(0)),dg=Array.from({length:q},()=>Array(cl.length).fill(0)),nz=false;
for(let e=0;e<A.length;e++){let [u,v]=A[e],fw=fam.some(T=>cross(src(T),u,v)),rv=fam.some(T=>cross(src(T),v,u)),slack=Q*c[e]-avg[e];ck(avg[e]>=0&&slack>=0,"average feasibility");if(fw)M+=slack;if(rv)M+=avg[e];if(cls[u]===cls[v])continue;
let h=flows.map((f,a)=>fw?c[e]+deltas[a][e]-f.f[e]:f.f[e]),R=h.reduce((s,x)=>s+x,0),Hmax=Math.max(...h),Hcap=c[e]+Math.max(...deltas.map(d=>Math.abs(d[e]))),sq=0,mx=0;
ck(R===(fw?slack:avg[e])&&h.every(x=>x>=0&&x<=Hcap),"chosen residual");
selected+=R;
for(let j=0;j<q;j++){let d=ds[j][e],g=gs[j][e],z=d-g,coeff=h.reduce((s,x,a)=>s+((a>>j&1)?1:-1)*x,0);ck(z===(fw?coeff:-coeff),"Fourier residual");sq+=z*z;mx=Math.max(mx,Math.abs(z));div[j][cls[u]]+=d;div[j][cls[v]]-=d;dg[j][cls[u]]+=g;dg[j][cls[v]]-=g;if(d)nz=true}
let varNum=Q*h.reduce((s,x)=>s+x*x,0)-R*R;ck(mx<=R&&sq<=varNum&&varNum<=R*(Q*Hmax-R)&&R*(Q*Hmax-R)<=R*(Q*Hcap-R),"vector Parseval");errInf+=mx;o.vector_arcs++}
ck(dg.every(a=>a.every(x=>x===0)),"component circulation");let vInf=0;for(let v=0;v<cl.length;v++){let d=div.map(a=>a[v]);vInf+=Math.max(0,...d.map(Math.abs))}
ck(vInf<=2*errInf&&errInf<=selected&&selected<=M&&M<=Q*fam.reduce((s,T)=>s+vals[T]-best,0),"vector max debt");o.quotient_bounds++;if(nz)o.nonzero_signed_supports++;if(errInf)o.positive_vector_debt++;if(M===0)o.neutral_bounds++;
for(let T of fam){let X=src(T),z=0;for(let e=0;e<A.length;e++){let [u,v]=A[e];if(cross(X,u,v))z+=Q*c[e]-avg[e];if(cross(X,v,u))z+=avg[e]}ck(z===Q*(vals[T]-best),"average cut");o.cut_identities++}

}
}
}
}
return o
}
console.log(JSON.stringify(replay(),null,2));
