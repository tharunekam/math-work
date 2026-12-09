console.log(JSON.stringify((function replay(){
const check=(c,m)=>{if(!c)throw Error(m)},pop=x=>{let c=0;while(x){x&=x-1n;c++}return c},parity=x=>{let s=0;while(x){x&=x-1;s^=1}return s};
let seed=123456789;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
function cube(n){
const N=1<<n,E=n*N/2,edges=[],eid=Array.from({length:n},()=>Array(N)),stars=Array(N).fill(0n),faces=[];
for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i))){const b=1n<<BigInt(edges.length),y=x^(1<<i);edges.push(b);eid[i][x]=eid[i][y]=b;stars[x]|=b;stars[y]|=b}
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){const vertices=[x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)],pair=vertices.map(v=>eid[i][v]|eid[j][v]);faces.push({vertices,pair,mask:pair[0]|pair[3]})}
function counts(G){let e=pop(G),v=0,f=0;for(const s of faces){const b=G&s.mask;if(!b)v++;if(b===s.mask)f++}return {e,v,f}}
function greedy(){let a=edges.slice(),G=0n;for(let j=a.length-1;j>0;j--){const k=rand()%(j+1);[a[j],a[k]]=[a[k],a[j]]}for(const b of a){const H=G|b;if(!faces.some(s=>(H&s.mask)===s.mask))G=H}return G}
return {n,N,E,edges,stars,faces,counts,greedy}
}
// Exact integral max flow for the doubled closure network.
function roof(w,arcs,vac){
const m=w.length,S=2*m,T=S+1,N=T+1,adj=Array.from({length:N},()=>[]);
function edge(a,b,c){const f={b,c,r:adj[b].length},r={b:a,c:0,r:adj[a].length};adj[a].push(f);adj[b].push(r)}
const weight=w.concat(w.map(a=>-a)),positive=weight.reduce((a,b)=>a+Math.max(b,0),0),inf=positive+1;
for(let i=0;i<2*m;i++){if(weight[i]>0)edge(S,i,weight[i]);else if(weight[i]<0)edge(i,T,-weight[i])}
for(const [a,b] of arcs){edge(a,b,inf);edge(b+m,a+m,inf)}
for(const [a,b] of vac){edge(a,b+m,inf);edge(b,a+m,inf)}
let flow=0;
for(;;){const pre=Array(N).fill(null),q=[S];pre[S]=[-1,-1];
for(let k=0;k<q.length&&!pre[T];k++){const a=q[k];for(let j=0;j<adj[a].length;j++){const e=adj[a][j];if(e.c>0&&!pre[e.b]){pre[e.b]=[a,j];q.push(e.b)}}}
if(!pre[T]){const f=w.map((_,i)=>Number(!!pre[i])+1-Number(!!pre[i+m]));return {f,val:w.reduce((s,x,i)=>s+x*f[i],0),dual:w.reduce((a,b)=>a+b,0)+positive-flow}}
let d=Infinity;for(let a=T;a!==S;){const [b,j]=pre[a];d=Math.min(d,adj[b][j].c);a=b}
for(let a=T;a!==S;){const [b,j]=pre[a],e=adj[b][j];e.c-=d;adj[a][e.r].c+=d;a=b}flow+=d}
}
const out={graphs:0,parity_sides:0,integer_switches:0,literal_switches:0,feasible_switches:0,price_checks:0,roof_checks:0,ternary_checks:0,persistence_checks:0,frustrated_half_cores:0,integral_gap_cases:0,strict_price_improvements:0,positive_surplus_vacancy_graphs:0,ratio_price_improvements:0,first_gap:null,by_dimension:{}};
function test(C,G){
const {n,N,E,stars,faces,counts}=C,A=counts(G);check(!A.f,"input full");out.graphs++;const bd=out.by_dimension[n]??={graphs:0,gaps:0,improvements:0};bd.graphs++;
const prices=[[1,0],[2,1]];if(2*A.e>E&&A.v){prices.push([2*A.v,2*A.e-E]);out.positive_surplus_vacancy_graphs++}
for(let side=0;side<2;side++){
out.parity_sides++;const verts=Array.from({length:N},(_,i)=>i).filter(x=>parity(x)===side),idx=Array(N);verts.forEach((x,i)=>idx[x]=i);
const m=verts.length,arcs=[],vac=[],deg=verts.map(x=>pop(G&stars[x])),d=Array(m).fill(0);
for(const F of faces){const z=F.vertices.map((x,i)=>[x,i]).filter(([x])=>parity(x)===side),[a,b]=z.map(([x])=>idx[x]),[u,v]=z.map(([_,i])=>pop(G&F.pair[i]));
if(u===0&&v===0){vac.push([a,b]);d[a]++;d[b]++}
else if(u===0&&v===2){arcs.push([a,b]);d[a]++;d[b]--}
else if(u===2&&v===0){arcs.push([b,a]);d[b]++;d[a]--}}
check(d.reduce((s,x)=>s+x,0)===2*A.v,"divergence");
const bit=(s,i)=>(s>>>i)&1,feasible=s=>arcs.every(([a,b])=>!bit(s,a)||bit(s,b))&&vac.every(([a,b])=>!bit(s,a)||!bit(s,b)),fvalid=f=>f.every(x=>x>=0&&x<=2)&&arcs.every(([a,b])=>f[a]<=f[b])&&vac.every(([a,b])=>f[a]+f[b]<=2),feasibleMasks=[];
const weights=prices.map(([a,b])=>deg.map((x,i)=>a*(n-2*x)+b*d[i])),best=prices.map(()=>0),score=(w,s)=>w.reduce((acc,x,i)=>acc+x*bit(s,i),0);
for(let s=0;s<(1<<m);s++){
out.integer_switches++;const ok=feasible(s);if(ok){out.feasible_switches++;feasibleMasks.push(s)}
if(n<=4||s%37===0||ok){let H=G;for(let i=0;i<m;i++)if(bit(s,i))H^=stars[verts[i]];const B=counts(H);out.literal_switches++;check(ok===!B.f,"geometry feasibility");
if(ok){let de=0,dv=0;for(let i=0;i<m;i++)if(bit(s,i)){de+=n-2*deg[i];dv+=d[i]}check(B.e-A.e===de&&A.v-B.v===dv,"linear price");for(let j=0;j<prices.length;j++){const [a,b]=prices[j];check(a*(B.e-A.e)-b*(B.v-A.v)===score(weights[j],s),"price");out.price_checks++}}}
if(ok)for(let j=0;j<weights.length;j++)best[j]=Math.max(best[j],score(weights[j],s))}
const ternaryMax=prices.map(()=>-Infinity);
if(n<=4)for(let s=0;s<3**m;s++){let q=s,f=[];for(let i=0;i<m;i++){f.push(q%3);q=Math.floor(q/3)}if(fvalid(f)){out.ternary_checks++;for(let j=0;j<weights.length;j++)ternaryMax[j]=Math.max(ternaryMax[j],weights[j].reduce((a,x,i)=>a+x*f[i],0))}}
for(let j=0;j<weights.length;j++){
const w=weights[j],{f,val,dual}=roof(w,arcs,vac);out.roof_checks++;check(fvalid(f)&&val===dual&&val>=2*best[j],"roof feasibility/duality");if(n<=4)check(val===ternaryMax[j],"roof optimum");
const fixed=f.reduce((s,x,i)=>s+(x===2?w[i]:0),0),half=f.reduce((s,x,i)=>s+(x===1?w[i]:0),0);check(val===2*fixed+half&&best[j]>=fixed,"fixed lower bound");
const g=Array.from({length:m},()=>[]);for(const [a,b] of arcs)if(f[a]===1&&f[b]===1){g[a].push([b,0]);g[b].push([a,0])}for(const [a,b] of vac)if(f[a]===1&&f[b]===1){g[a].push([b,1]);g[b].push([a,1])}
let good=true,col=Array(m).fill(-1);for(let i=0;i<m;i++)if(f[i]===1&&col[i]===-1){col[i]=0;const q=[i];for(let k=0;k<q.length;k++)for(const [b,t] of g[q[k]]){const c=col[q[k]]^t;if(col[b]===-1){col[b]=c;q.push(b)}else if(col[b]!==c)good=false}}
if(!good)out.frustrated_half_cores++;else check(val===2*best[j],"gauge integrality");
if(val>2*best[j]){out.integral_gap_cases++;bd.gaps++;check(!good&&half>=val-2*best[j],"gap obstruction");if(!out.first_gap)out.first_gap={n,mask:"0x"+G.toString(16),side,price:prices[j],twice_lp:val,integer:best[j],half:f.filter(x=>x===1).length}}
if(best[j]>0){out.strict_price_improvements++;bd.improvements++;if(j===2)out.ratio_price_improvements++}
for(const s of feasibleMasks){let t=0;for(let i=0;i<m;i++)if(f[i]===2||(f[i]===1&&bit(s,i)))t|=1<<i;check(feasible(t)&&score(w,t)>=score(w,s),"persistent clamp");out.persistence_checks++;const h=f.map((x,i)=>x+bit(s,i)-bit(t,i));check(fvalid(h),"persistence perturbation")}
}}
}
const C3=cube(3);for(let s=0n;s<(1n<<BigInt(C3.E));s++)if(!C3.counts(s).f)test(C3,s);
const C4=cube(4);for(let k=0;k<36;k++){const G=C4.greedy();test(C4,G);const occupied=C4.edges.filter(x=>G&x);test(C4,G^occupied[rand()%occupied.length])}
const C5=cube(5);test(C5,0xb6df79ef7a97e95cbff4n);test(C5,C5.greedy());
check(out.by_dimension[3].graphs===2902,"Q3 census");return out;
})(), null, 2));
