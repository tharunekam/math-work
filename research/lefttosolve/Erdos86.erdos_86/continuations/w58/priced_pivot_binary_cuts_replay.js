"use strict";
function replay(){
const out={schema:1,graphs:{},masks:0,matching_masks:0,positive_matching_masks:0,product_repairs:0,orientation_cuts:0,phase_cuts:0,arbitrary_phase_list_cuts:0,strict_star_then_cut:0,strict_best_cut_vs_star:0,first_strict:null,first_full_gap:null};
const ck=(x,m)=>{if(!x)throw Error(m)};const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};let seed=58017;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
function cut(c,pair,lists){
const m=lists.length,S=m,T=m+1,N=m+2,cap=Array.from({length:N},()=>Array(N).fill(0));
for(let d=0;d<m;d++){cap[S][d]+=c[d][lists[d][1]];cap[d][T]+=c[d][lists[d][0]]}
for(const [d,k,h,l] of pair){let a=lists[d].indexOf(k),b=lists[h].indexOf(l);if(a<0||b<0)continue;ck(a!==b,"submodular pair");if(a===0)cap[d][h]++;else cap[h][d]++}
let flow=0;while(true){let par=Array(N).fill(-1),q=[S];par[S]=S;for(let a=0;a<q.length&&par[T]<0;a++){let u=q[a];for(let v=0;v<N;v++)if(par[v]<0&&cap[u][v]>0){par[v]=u;q.push(v)}}if(par[T]<0){return {value:flow,labels:lists.map((l,d)=>l[par[d]<0?1:0])}}
let f=Infinity;for(let v=T;v!==S;v=par[v])f=Math.min(f,cap[par[v]][v]);for(let v=T;v!==S;v=par[v]){let u=par[v];cap[u][v]-=f;cap[v][u]+=f}flow+=f;
}}
for(let n=2;n<=5;n++){
const N=1<<n,K=N/2,E=[],F=[],idx=new Map();
for(let a=0;a<n;a++)for(let x=0;x<N;x++)if(!(x>>a&1)){idx.set(x*n+a,E.length);E.push([x,a])}
const eid=(x,a)=>idx.get((x&~(1<<a))*n+a);
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let x=0;x<N;x++)if(!(x&(1<<a|1<<b)))F.push({a,b,x,es:[eid(x,a),eid(x^(1<<b),a),eid(x,b),eid(x^(1<<a),b)]});
const valid=g=>F.every(f=>!f.es.every(e=>g[e]));const vacancy=g=>F.reduce((s,f)=>s+Number(f.es.every(e=>!g[e])),0);
const gs=[];if(n<=3){for(let g=0;g<2**E.length;g++){let v=Uint8Array.from({length:E.length},(_,i)=>g>>i&1);if(valid(v))gs.push(v)}}else{for(let r=0;r<32;r++){const g=new Uint8Array(E.length);let ids=E.map((_,i)=>i);for(let j=ids.length-1;j>0;j--){let k=rnd()%(j+1);[ids[j],ids[k]]=[ids[k],ids[j]]}for(const e of ids){if(r%4===0&&rnd()%3===0)continue;g[e]=1;if(!valid(g))g[e]=0}gs.push(g)}}out.graphs[n]=gs.length;
for(let gi=0;gi<gs.length;gi++){const g=gs[gi];for(let i=0;i<n;i++){
const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1));const mixed=F.filter(f=>f.a===i||f.b===i);let Ts=n<=4?Array.from({length:2**K},(_,t)=>t):[0,2**K-1,...Array.from({length:80},()=>rnd()&(2**K-1))];
for(const T of Ts){out.masks++;const J=g.slice();for(let k=0;k<K;k++)J[eid(sites[k],i)]=T>>k&1;
const D=mixed.filter(f=>f.es.every(e=>J[e])),used=new Set();let ok=true;for(const f of D){const a=f.a===i?f.b:f.a,x=f.x,y=x^(1<<a);if(used.has(x)||used.has(y)){ok=false;break}used.add(x);used.add(y)}
if(!ok)continue;out.matching_masks++;if(!D.length||D.length>5)continue;out.positive_matching_masks++;
const own=new Map(),full=new Set(D),c=D.map(()=>[0,0,0,0]),pair=[];let fixed=0;
for(let d=0;d<D.length;d++)for(let k=0;k<4;k++)own.set(D[d].es[k],[d,k]);
const phase=(d,k)=>parity(E[D[d].es[k]][0]),orient=(d,k)=>Number(E[D[d].es[k]][1]===i);
for(const f of F){if(full.has(f))continue;const present=f.es.filter(e=>J[e]);if(!present.length){fixed++;continue}if(present.some(e=>!own.has(e)))continue;ck(present.length<=2,"pair at most");
if(present.length===1){const [d,k]=own.get(present[0]);c[d][k]++}else{const [d,k]=own.get(present[0]),[h,l]=own.get(present[1]);ck(d!==h&&phase(d,k)!==phase(h,l)&&orient(d,k)===orient(h,l),"pair geometry");pair.push([d,k,h,l])}}
function energy(l){let z=0;for(let d=0;d<D.length;d++)z+=c[d][l[d]];for(const [d,k,h,v] of pair)z+=Number(l[d]===k&&l[h]===v);return z}
const m=D.length,A=1<<m,byO=Array(A).fill(Infinity),byP=Array(A).fill(Infinity);let all=Infinity;
for(let z=0;z<4**m;z++){const l=D.map((_,d)=>z>>(2*d)&3),cost=energy(l),h=J.slice();let om=0,pm=0;for(let d=0;d<m;d++){h[D[d].es[l[d]]]=0;om|=orient(d,l[d])<<d;pm|=phase(d,l[d])<<d}ck(valid(h)&&vacancy(h)===fixed+cost,"literal repair");out.product_repairs++;all=Math.min(all,cost);byO[om]=Math.min(byO[om],cost);byP[pm]=Math.min(byP[pm],cost)}
const choose=(d,o,b)=>[0,1,2,3].find(k=>orient(d,k)===o&&phase(d,k)===b);
let bestO=Infinity,bestP=Infinity;for(let t=0;t<A;t++){
const ol=D.map((_,d)=>[choose(d,t>>d&1,0),choose(d,t>>d&1,1)]),pl=D.map((_,d)=>{let b=t>>d&1;return [choose(d,b,b),choose(d,1-b,b)]});
let x=cut(c,pair,ol),y=cut(c,pair,pl);ck(x.value===byO[t]&&energy(x.labels)===x.value,"orientation cut");ck(y.value===byP[t]&&energy(y.labels)===y.value,"phase cut");out.orientation_cuts++;out.phase_cuts++;bestO=Math.min(bestO,x.value);bestP=Math.min(bestP,y.value);
}
ck(bestO===all&&bestP===all,"exact union");
let star=Infinity,anchored=Infinity;for(let t=0;t<1<<n;t++){let l=D.map((f,d)=>{let j=f.a===i?f.b:f.a,a=choose(d,1,t>>i&1),b=choose(d,0,t>>j&1);return c[d][a]<=c[d][b]?a:b});let z=energy(l);ck(z===l.reduce((s,k,d)=>s+c[d][k],0),"star");if(z>star)continue;
const lists=l.map((k,d)=>{let b=phase(d,k),a=[0,1,2,3].filter(h=>phase(d,h)!==b).sort((a,b)=>c[d][a]-c[d][b])[0];return b?[a,k]:[k,a]});let v=cut(c,pair,lists);ck(v.value===energy(v.labels)&&v.value<=z,"anchored cut");let brute=Infinity;for(let t=0;t<A;t++)brute=Math.min(brute,energy(lists.map((p,d)=>p[t>>d&1])));ck(v.value===brute,"arbitrary opposite-phase lists");out.arbitrary_phase_list_cuts++;
let ol=l.map((k,d)=>[choose(d,orient(d,k),0),choose(d,orient(d,k),1)]);let q=cut(c,pair,ol);if(z<star){star=z;anchored=Math.min(v.value,q.value)}else anchored=Math.min(anchored,v.value,q.value)
}
if(anchored<star){out.strict_star_then_cut++;if(!out.first_strict)out.first_strict={n,graph:gi,edges:Array.from(g).flatMap((x,e)=>x?[e]:[]),axis:i,T,m,all:fixed+all,star:fixed+star,anchored:fixed+anchored}}
if(all<star){out.strict_best_cut_vs_star++;if(!out.first_full_gap)out.first_full_gap={n,graph:gi,edges:Array.from(g).flatMap((x,e)=>x?[e]:[]),axis:i,T,m,all:fixed+all,star:fixed+star}}
}}}
}
return out;
}
console.log(JSON.stringify(replay(),null,2));
