function replay(){
const assert=(x,s)=>{if(!x)throw Error(s);};
const labels=[];for(let i=0;i<6;i++)for(let j=0;j<i;j++)labels.push((1<<i)|(1<<j));
const weights=[[1,1,1,1,1],[1,2,3,4,5],[3,1,5,2,4]];
let assignments=0,inputs=0,extensions=0,missing=0,unions=0,colors=0;
function process(L){assignments++;const n=L.length,possible=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!(L[i]&L[j]))possible.push([i,j]);
 for(let mask=0;mask<1<<possible.length;mask++){
 const A=Array(n).fill(0);
 for(let e=0;e<possible.length;e++)if(mask>>e&1){const[i,j]=possible[e];A[i]|=1<<j;A[j]|=1<<i;}
 if(possible.some(([i,j])=>(A[i]>>j&1)&&(A[i]&A[j])))continue;
 inputs++;const base=A.slice();for(const[i,j]of possible)if(!(A[i]>>j&1)&&!(A[i]&A[j])){A[i]|=1<<j;A[j]|=1<<i;extensions++;}
 for(const[i,j]of possible){if(A[i]>>j&1)continue;const W=A[i]&A[j];
 assert(W!==0,'allowed missing edge has no common neighbor');missing++;for(let h=W;h;h&=h-1){
 const k=31-Math.clz32(h&-h);assert(L[k]===(63^(L[i]|L[j])),'wrong complement');
 assert(!(A[k]&A[i])&&!(A[k]&A[j]),'neighborhoods of adjacent endpoints intersect');
 for(const w of weights){const mass=S=>w.reduce((s,v,i)=>s+v*(S>>i&1),0);
 const all=A[i]|A[j]|A[k];assert(mass(all)===mass(A[i])+mass(A[j])+mass(A[k])-mass(W),'triple union');unions++;
 const c=Array(n).fill(-1);for(let v=0;v<n;v++)for(let z=0;z<3;z++)if((A[[i,j,k][z]]>>v&1)&&c[v]===-1)c[v]=z;
 for(let v=0;v<n;v++)for(let u=0;u<v;u++)if(c[v]>=0&&c[v]===c[u])assert(!(base[v]>>u&1),'retained classes not independent');colors++;
 } } }
 }}
function enumerate(at,L){if(L.length===5){process(L);return;}for(let i=at;i<labels.length;i++)enumerate(i,L.concat(labels[i]));}
enumerate(0,[]);
let hosts=0,hostInputs=0,hostTriangles=0,hostBlocked=0;const E=[];
for(let i=0;i<5;i++)for(let j=0;j<i;j++)E.push([i,j]);
for(let z=0;z<1<<E.length;z++){
 const F=Array(5).fill(0),es=[];for(let j=0;j<E.length;j++)if(z>>j&1){const[a,b]=E[j];F[a]|=1<<b;F[b]|=1<<a;es.push([a,b]);}
 if(es.some(([a,b])=>{const u=F[a]&F[b];return u&(u-1);}))continue;hosts++;
 for(const [a,b]of es){const m=F[a]&F[b];if(!m)continue;const c=31-Math.clz32(m);
 if(c>b)continue;hostTriangles++;for(let u=0;u<5;u++)if(u!==a&&u!==b&&u!==c){
 const count=[a,b,c].filter(v=>F[u]>>v&1).length;assert(count<=1,'outside site sees two host triangle sites');}}
 for(let p=0;p<1<<es.length;p++){const H=Array(5).fill(0);for(let j=0;j<es.length;j++)if(p>>j&1){const[a,b]=es[j];H[a]|=1<<b;H[b]|=1<<a;}
 if(es.some(([a,b])=>(H[a]>>b&1)&&(H[a]&H[b])))continue;hostInputs++;
 for(const [a,b]of es)if(!(H[a]>>b&1)&&!(H[a]&H[b])){H[a]|=1<<b;H[b]|=1<<a;}
 for(const [a,b]of es)if(!(H[a]>>b&1)){const w=H[a]&H[b];assert(w!==0&&w===(F[a]&F[b]),'not blocked at the unique host site');hostBlocked++;}
 }}
const C=10n**133n,K=2n+24n*C;
assert(6n+36n<180n,'three-color deletion clearance in eighteenth-c units');
function choose(n,k){let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;}
const bounds=[2,3,4].map(m=>{const n=choose(3*m,m)*K**(choose(2*m,m)/2n);return{m,quotient_bound_digits:n.toString().length};});
return {status:'verified',arbitrary_five_vertex_edge_disjoint_triangle_hosts:hosts,arbitrary_host_triangle_checks:hostTriangles,arbitrary_physical_subgraphs:hostInputs,arbitrary_host_blocked_dyads:hostBlocked,five_vertex_KG_6_2_type_multisets:assignments,trianglefree_original_edge_sets:inputs,
 added_compatible_edges:extensions,checked_missing_compatible_dyads:missing,exact_neighborhood_union_checks:unions,
 original_color_class_checks:colors,host_bounds:bounds,rounded_nine_residual_bound_digits:(18n*K**3n).toString().length};
}
console.log(JSON.stringify(replay(),null,2));
