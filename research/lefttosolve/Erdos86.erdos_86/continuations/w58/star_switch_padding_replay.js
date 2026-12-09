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

const out={base_graphs:0,lifts:0,layer_roof_checks:0,lift_roof_checks:0,integer_exhaustions:0,integer_masks:0,literal_optima:0,objective_decompositions:0,phase_checks:0,nonproduct_checks:0,parity_variance_checks:0,gap_lifts:0,ratio_checks:0,independent_variance_checks:0};
const edge=(C,i,x)=>C.edges[i*(C.N/2)+(x&((1<<i)-1))+((x>>>(i+1))<<i)];
function data(C,G,side,a,b){
 const verts=Array.from({length:C.N},(_,i)=>i).filter(x=>parity(x)===side),idx=new Map(verts.map((x,i)=>[x,i])),arcs=[],vac=[],w=verts.map(x=>a*(C.n-2*pop(G&C.stars[x])));
 for(const F of C.faces){const z=F.vertices.map((x,i)=>[x,i]).filter(([x])=>parity(x)===side),[i,j]=z.map(([x])=>idx.get(x)),[u,v]=z.map(([_,t])=>pop(G&F.pair[t]));if(u===0&&v===0){vac.push([i,j]);w[i]+=b;w[j]+=b}else if(u===0&&v===2){arcs.push([i,j]);w[i]+=b;w[j]-=b}else if(u===2&&v===0){arcs.push([j,i]);w[j]+=b;w[i]-=b}}
 const valid=(f,M)=>arcs.every(([i,j])=>f[i]<=f[j])&&vac.every(([i,j])=>f[i]+f[j]<=M),score=f=>w.reduce((s,v,i)=>s+v*f[i],0);
 return {verts,idx,arcs,vac,w,valid,score};
}
function integer(D){let best=0,f=Array(D.w.length).fill(0);check(D.w.length<=16,"integer limit");for(let s=0;s<2**D.w.length;s++){out.integer_masks++;let g=D.w.map((_,i)=>(s>>>i)&1);if(D.valid(g,1)&&D.score(g)>best){best=D.score(g);f=g}}out.integer_exhaustions++;return {best,f}}
function lift(B,Hs,r,phase){let C=cube(B.n+r),G=0n;for(let x=0;x<C.N;x++)for(let i=0;i<C.n;i++)if(!(x&(1<<i))){let keep=i<B.n?!!(Hs[x>>B.n]&edge(B,i,x&(B.N-1))):parity(x)===((phase>>>(i-B.n))&1);if(keep)G|=edge(C,i,x)}return {C,G}}
function literal(C,G,D,f,a,b){let H=G;for(let i=0;i<f.length;i++)if(f[i])H^=C.stars[D.verts[i]];const x=C.counts(G),y=C.counts(H);check(!y.f&&a*(y.e-x.e)+b*(x.v-y.v)===D.score(f),"literal optimum");out.literal_optima++}
function test(B,Hs,r,phase,a,b,product,exhaust){
 const {C,G}=lift(B,Hs,r,phase),n=C.n,k=B.n;check(!C.counts(G).f,"lift free");out.lifts++;
 for(let side=0;side<2;side++){
  const D=data(C,G,side,a,b),R=roof(D.w,D.arcs,D.vac);check(D.valid(R.f,2)&&R.val===R.dual,"roof");out.lift_roof_checks++;
  const layers=Hs.map((H,z)=>{const L=data(B,H,side^parity(z),a,b),Q=roof(L.w,L.arcs,L.vac);check(L.valid(Q.f,2)&&Q.val===Q.dual,"layer roof");out.layer_roof_checks++;return {L,Q}});
  const bound=layers.reduce((s,L)=>s+L.Q.val,0);check(R.val<=bound,"general upper");
  let old=0,rr=0,mix=0,rrEdge=0;const f=R.f;
  for(let z=0;z<Hs.length;z++){const {L}=layers[z],g=L.verts.map(u=>f[D.idx.get(u+(z<<k))]);check(L.valid(g,2),"restriction");old+=L.score(g)}
  for(let j=0;j<D.verts.length;j++){let x=D.verts[j],h=0;for(let i=k;i<n;i++)if(G&edge(C,i,x))h++;rrEdge+=f[j]*(r-2*h)}
  for(const [i,j] of D.arcs){const x=D.verts[i],y=D.verts[j],z=(x^y)>>k;if(z){if((z&(z-1))===0)mix+=f[j]-f[i];else rr+=f[j]-f[i]}}
  check(rr>=0&&mix>=0&&rrEdge<=0&&(r-1)*rrEdge===-2*rr,"replaced edge debt");
  check(R.val===old+a*rrEdge-b*(mix+rr),"decomposition");out.objective_decompositions++;
  if(r>=3)for(let u=0;u<B.N;u++){const fiber=D.verts.map((x,i)=>[x,i]).filter(([x])=>(x&(B.N-1))===u),l=fiber.length,sum=fiber.reduce((s,[,i])=>s+f[i],0),sq=fiber.reduce((s,[,i])=>s+f[i]**2,0);let A=0;for(const [i,j] of D.arcs)if((D.verts[i]&(B.N-1))===u&&(D.verts[j]&(B.N-1))===u)A+=f[j]-f[i];
   check((r-1)*(l*sq-sum*sum)<=3*l*A,"variance comparison");out.parity_variance_checks++}
  if(product){
   check(R.val===bound&&mix===0,"exact roof product");out.phase_checks++;
   if(a>0&&r>=3){for(let u=0;u<B.N;u++){const g=D.verts.map((x,i)=>[x,i]).filter(([x])=>(x&(B.N-1))===u).map(([,i])=>f[i]);check(g.every(v=>v===g[0]),"optimal fiber constancy")}}
   const L0=data(B,Hs[0],0,a,b),L1=data(B,Hs[0],1,a,b),I0=integer(L0),I1=integer(L1),goal=2**(r-1)*(I0.best+I1.best);
   const g=D.verts.map(x=>{let u=x&(B.N-1);return parity(u)?I1.f[L1.idx.get(u)]:I0.f[L0.idx.get(u)]});
   check(D.valid(g,1)&&D.score(g)===goal,"lift optimum");literal(C,G,D,g,a,b);if(exhaust)check(integer(D).best===goal,"literal exact integer");
   if(R.val>2*goal)out.gap_lifts++;
   const A=B.counts(Hs[0]),Z=C.counts(G);check(2*Z.e-C.E===2**r*(2*A.e-B.E)&&Z.v===2**r*A.v,"ratio scaling");out.ratio_checks++;
  }else out.nonproduct_checks++;
 }
}
const B2=cube(2);for(let H=0n;H<16n;H++)if(!B2.counts(H).f){out.base_graphs++;for(const [a,b] of [[1,0],[2,1]])test(B2,Array(4).fill(H),2,Number(H)%4,a,b,true,true)}
const B3=cube(3);let samples=[0n,1n,0x123n];for(let i=0;i<18;i++)samples.push(B3.greedy());samples=samples.filter(H=>!B3.counts(H).f);
for(const H of samples){out.base_graphs++;let A=B3.counts(H),prices=[[1,0],[2,1]];if(2*A.e>B3.E&&A.v)prices.push([2*A.v,2*A.e-B3.E]);for(const [a,b] of prices){test(B3,Array(4).fill(H),2,rand()%4,a,b,true,false);test(B3,Array(8).fill(H),3,rand()%8,a,b,true,false)}}
for(let i=0;i<20;i++){let r=2+i%2,Hs=Array.from({length:2**r},()=>B3.greedy());test(B3,Hs,r,rand()%(2**r),2,1,false,false)}
for(let r=3;r<=9;r++)for(let side=0;side<2;side++)for(let t=0;t<100;t++){
 const Z=Array.from({length:1<<r},(_,z)=>z).filter(z=>parity(z)===side),f=Array(1<<r).fill(0);
 const weights=Array.from({length:r},()=>rand()%9),cut=rand()%(9*r+1);
 for(const z of Z){let v=0;for(let i=0;i<r;i++)if(z&(1<<i))v+=weights[i];f[z]=Math.min(2,Math.max(0,v-cut+1))}
 let A=0,C=0,D=0;for(const z of Z)for(let i=0;i<r;i++)for(let j=i+1;j<r;j++){const y=z^(1<<i)^(1<<j);if(y<z)continue;let d=Math.abs(f[z]-f[y]);D+=d*d;if(!(z&((1<<i)|(1<<j)))){check(f[z]<=f[y],"monotone");A+=d}else C+=d}
 const m=Z.length,s=Z.reduce((a,z)=>a+f[z],0),q=Z.reduce((a,z)=>a+f[z]**2,0);
 check(C<=2*A&&2*(r-1)*(m*q-s*s)<=m*D&&D<=2*(A+C),"independent variance comparison");out.independent_variance_checks++;
}
return out;
})(),null,2));
