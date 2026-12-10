"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
function pc(x){x>>>=0;let c=0;while(x){x&=x-1;c++}return c;}
function cube(n){const N=1<<n,edges=[],idx=Array.from({length:n},()=>Array(N));for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x>>i&1)){idx[i][x]=idx[i][x^(1<<i)]=edges.length;edges.push([x,x^(1<<i),i]);}const faces=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){let v=[x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)];faces.push({v,e:[idx[i][v[0]],idx[i][v[2]],idx[j][v[0]],idx[j][v[1]]]});}return{n,N,edges,idx,faces};}
function stats(Q,T){let k=0,b=0,a=0,c=0,zero=0,deg3=0;const ds=Array(Q.N).fill(0);for(let x=0;x<Q.N;x++)if(T[x])k++;for(const [x,y] of Q.edges){if(T[x]&&T[y])a++;if(T[x])ds[y]++;if(T[y])ds[x]++;}for(const z of ds){b+=z*(z-1)/2;c+=z*(z-1)*(z-2)/6;deg3+=z===3?1:0;}assert(b%2===0,"pair count");b/=2;for(const F of Q.faces)if(F.v.every(x=>!T[x]))zero++;return{k,b,a,c,zero,ds,deg3};}
let out={schema:1,finite_masks:0,free_masks:0,omitted_sets:0,exact_pair_candidates:0,strict_three_face_correction:0,strict_cubic_pair_bound:0,exact_capacity_histogram:{},sampled_pairs:0,actual_three_faces:0,integer_averaging_checks:0,face_capacity_checks:0,parity_capacity_checks:0,cubic_capacity_checks:0};
const Q=cube(3),E=Q.edges.length,full=(1<<E)-1,fs=Q.faces.map(f=>f.e.reduce((s,i)=>s|(1<<i),0)),free=[],best=Array(1<<E).fill(-1);
for(let a=0;a<=full;a++){out.finite_masks++;if(fs.every(f=>(a&f)!==f)){free.push(a);best[a]=pc(a);}}
out.free_masks=free.length;
for(let a=0;a<=full;a++)for(let i=0;i<E;i++)if(a>>i&1)best[a]=Math.max(best[a],best[a^(1<<i)]);
for(let t=0;t<256;t++){let T=Array.from({length:8},(_,i)=>t>>i&1),Z=stats(Q,T),forbidden=0;for(let i=0;i<E;i++){let [x,y]=Q.edges[i];if(!T[x]&&!T[y])forbidden|=1<<i;}
let opt=-1;for(const A of free){opt=Math.max(opt,pc(A)+best[full^(A&forbidden)]);out.exact_pair_candidates++;}
const cap=12+3*Z.k-2*Z.b+2*Z.c,face=18-Z.zero;assert(opt<=cap&&opt<=face,"exact optimum");out.omitted_sets++;out.exact_capacity_histogram[opt]=(out.exact_capacity_histogram[opt]||0)+1;if(opt<face)out.strict_three_face_correction++;if(cap<face)out.strict_cubic_pair_bound++;}
let seed=0x7a31b6c2;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
function sample(Q){let a=Array(Q.edges.length).fill(0),ord=a.map((_,i)=>i);for(let i=ord.length-1;i>0;i--){let j=rnd(i+1);[ord[i],ord[j]]=[ord[j],ord[i]];}let incident=Array.from({length:a.length},()=>[]);for(const F of Q.faces)for(const e of F.e)incident[e].push(F.e);for(const e of ord)if(rnd(5)!==0&&!incident[e].some(f=>f.every(i=>i===e||a[i])))a[e]=1;return a;}
for(const m of [3,4,5,6]){let Q=cube(m),N=Q.N;for(let rep=0;rep<96;rep++){let A=sample(Q),B=sample(Q),T=Array.from({length:N},()=>rnd(7)===0?1:0);for(let i=0;i<A.length;i++)if(A[i]&&B[i]){let [x,y]=Q.edges[i];if(!T[x]&&!T[y])T[rnd(2)?x:y]=1;}
let s=stats(Q,T),sum=A.reduce((v,x,i)=>v+x+B[i],0),QF=Q.faces.length;
assert(4*QF*sum <= m*N*(3*QF-s.zero),"face cap");out.face_capacity_checks++;
let parity=[0,0];for(let x=0;x<N;x++)if(T[x])parity[pc(x)%2]++;
assert(2*(m-1)*sum*N <= (m*N+2*m*s.k)*(m-1)*N-(2*m*m*(parity[0]**2+parity[1]**2)-m*s.k*N)-(m-1)*s.a*N,"parity cap");out.parity_capacity_checks++;
let sumT=0,sumB=0,sumC=0,sumEdges=0,faces=0;
for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++){let mask=(1<<i)|(1<<j)|(1<<k);for(let base=0;base<N;base++)if(!(base&mask)){let verts=[];for(let bits=0;bits<8;bits++)verts.push(base|((bits&1)?1<<i:0)|((bits&2)?1<<j:0)|((bits&4)?1<<k:0));let local=stats(cube(3),verts.map(x=>T[x]));let e=0;for(const x of verts)for(const l of [i,j,k])if(!(x>>l&1)){let z=Q.idx[l][x];e+=A[z]+B[z];}assert(e<=12+3*local.k-2*local.b+2*local.c,"3face");sumT+=local.k;sumB+=local.b;sumC+=local.c;sumEdges+=e;faces++;out.actual_three_faces++;}}
assert(sumT*N===faces*8*s.k,"T average");assert(sumB*N*m*(m-1)===faces*48*s.b,"pair average");assert(sumC*N*m*(m-1)*(m-2)===faces*48*s.c,"triple average");assert(sumEdges*m*N===24*faces*sum,"edge average");out.integer_averaging_checks+=4;
let k=s.k;if(4*k<=N){assert(12*(m-1)*N*N*sum<=6*m*N**3*(m-1)+12*m*k*N*N*(m-1)-4*m*(m-1)*(3*k*k*N-2*k**3)+3*m*N**3,"cubic cap small");}else{assert(24*(m-1)*sum<=13*m*N*(m-1)+15*m*k*(m-1)+6*m*N,"cubic cap large");}out.cubic_capacity_checks++;out.sampled_pairs++;}}
console.log(JSON.stringify(out));
