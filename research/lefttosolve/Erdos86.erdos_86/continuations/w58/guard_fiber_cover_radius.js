"use strict";
function replay(){
 const check=(c,m)=>{if(!c)throw Error(m)};
 const out={schema:1,graphs:{},cover_tests:0,opposite_pair_tests:0,incidence_tests:0,guard_partitions:0,guard_fibers:0,common_cover_checks:0,tangent_tests:0,robust_edit_tests:0,aggregate_tests:0,positive_guard_surplus:0,positive_robust_lower_bounds:0};
 let seed=0x3f24bc19;const rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
 function edges(n){let N=1<<n,e=[];for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))e.push([i,x]);return e}
 function make(n,es,mask){let N=1<<n,a=new Uint8Array(n*N);for(let t=0;t<es.length;t++)if(mask&(1<<t)){let [i,x]=es[t];a[i*N+x]=a[i*N+(x^(1<<i))]=1}return a}
 function scan(n,a){let N=1<<n,e=0,z=0,f=0;for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))e+=a[i*N+x];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){let s=a[i*N+x]+a[i*N+(x^(1<<j))]+a[j*N+x]+a[j*N+(x^(1<<i))];if(!s)z++;if(s===4)f++}return {e,z,f}}
 function graphs(n){let es=edges(n),N=1<<n,gs=[];if(n<=3){for(let mask=0;mask<2**es.length;mask++){let a=make(n,es,mask);if(!scan(n,a).f)gs.push(a)}}else for(let t=0;t<48;t++){let a=new Uint8Array(n*N),ord=es.slice();for(let j=ord.length-1;j>0;j--){let k=rng()%(j+1);[ord[j],ord[k]]=[ord[k],ord[j]]}for(let [i,x] of ord){if(t%3===0&&rng()%4===0)continue;a[i*N+x]=a[i*N+(x^(1<<i))]=1;if(scan(n,a).f)a[i*N+x]=a[i*N+(x^(1<<i))]=0}gs.push(a)}return gs}
 function cover(n,a,T,requireCover){
  let N=1<<n,t=T.reduce((s,v)=>s+v,0),e=0,ds=0,b=0,cover=true;
  for(let x=0;x<N;x++){
   if(T[x]){for(let i=0;i<n;i++)ds+=a[i*N+x]}
   for(let i=0;i<n;i++)if(!(x&(1<<i))&&a[i*N+x]){
    e++;if(!T[x]&&!T[x^(1<<i)])cover=false;
   }
   if(T[x])for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let y=x^(1<<i)^(1<<j);if(x<y&&T[y]){
    b++;check(!(a[i*N+x]&&a[j*N+x]&&a[i*N+y]&&a[j*N+y]),"opposite full square");out.opposite_pair_tests++;
   }}
  }
  let neighbors=0;for(let x=0;x<N;x++){let d=0;for(let i=0;i<n;i++)d+=T[x^(1<<i)];neighbors+=d*(d-1)/2}
  check(neighbors===2*b,"two common neighbors");check(4*N*b>=n*n*t*t-n*N*t,"Jensen distance-two bound");
  check((n-1)*(n*t-ds)>=b,"missing-incidence charge");out.incidence_tests++;
  if(requireCover)check(cover,"common graph cover");
  if(cover){check(e<=ds,"covered edge incidence");check(4*(n-1)*N*e<=4*n*(n-1)*N*t-n*n*t*t+n*N*t,"square-free cover bound");out.cover_tests++}
 }
 function restrict(n,a,D,G,y){
  let m=D.length,N=1<<n,M=1<<m,b=new Uint8Array(m*M);
  function lift(x){let z=0;for(let i=0;i<m;i++)if(x&(1<<i))z|=1<<D[i];for(let j=0;j<G.length;j++)if(y&(1<<j))z|=1<<G[j];return z}
  for(let i=0;i<m;i++)for(let x=0;x<M;x++)b[i*M+x]=a[D[i]*N+lift(x)];return {b,lift}
 }
 function partition(n,a,D,G){
  let m=D.length,k=G.length,M=1<<m,K=1<<k,N=1<<n,E=m*M/2,F=m*(m-1)*M/8;
  let layers=Array.from({length:K},(_,y)=>restrict(n,a,D,G,y)),stats=layers.map(o=>scan(m,o.b));
  let fibers=[];out.guard_partitions++;
  for(let j=0;j<k;j++)for(let y=0;y<K;y++)if(!(y&(1<<j))){
   let z=y^(1<<j),C=layers[y].b.map((v,i)=>v&layers[z].b[i]),T=Uint8Array.from({length:M},(_,x)=>1-a[G[j]*N+layers[y].lift(x)]);
   let t=T.reduce((s,v)=>s+v,0),c=scan(m,C);
   check(!c.f,"common square-free");cover(m,C,T,true);
   check(c.e>=stats[y].e+stats[z].e-E,"overlap lower bound");out.common_cover_checks++;out.guard_fibers++;
   fibers.push({y,z,t});
  }
  // L=3/4 is the face-incidence upper bound, for every nonnegative price.
  // d_y scaled by H=8 E F. Price lambda' is ell/2 for ell in {0,1,2}.
  const H=8*E*F;
  for(let ell of [0,1,2]){
   let deficits=stats.map(s=>6*E*F-8*F*s.e+4*ell*E*s.z);
   for(let d of deficits)check(d>=0,"layer score upper bound");
   let sumd=deficits.reduce((s,d)=>s+d,0),sumg=fibers.reduce((s,f)=>s+M-f.t,0),sumr=fibers.reduce((s,f)=>s+Math.min(f.t,M-f.t),0);
   if(sumg>fibers.length*M/2)out.positive_guard_surplus++;
   for(let [b,B] of [[1,8],[1,5],[1,4],[17,64]]){
    // h_m(b/B) <= 1/4 iff 4B(m-1)b - m b^2 + b B <= B^2(m-1).
    let hm=4*B*(m-1)*b-m*b*b+b*B,den=B*B*(m-1);
    if(hm>den)continue;
    // derivative c = [4B(m-1)+B-2mb]/[4B(m-1)].
    let c=4*B*(m-1)+B-2*m*b,d=4*B*(m-1);
    for(let f of fibers){
     let {t,y,z}=f,dd=deficits[y]+deficits[z],r=Math.min(t,M-t),g=M-t;
     // q >= b/B - (d_y+d_z)/(2 c/d)
     check(2*H*c*(B*t-b*M)+B*M*d*dd>=0,"tangent inverse bound");out.tangent_tests++;
     // (1-beta) r >= beta g - (d_y+d_z)/(2 c/d)
     check(2*H*c*((B-b)*r-b*g)+B*M*d*dd>=0,"fiber robust radius");out.robust_edit_tests++;
    }
    // sum of d_y+d_z over guard edges equals k*sumd.
    let lower=2*H*c*b*sumg-B*M*d*k*sumd;
    check(2*H*c*(B-b)*sumr>=lower,"aggregate robust radius");out.aggregate_tests++;
    if(lower>0)out.positive_robust_lower_bounds++;
   }
  }
 }
 for(let n=2;n<=5;n++){
  let gs=graphs(n),N=1<<n;out.graphs[n]=gs.length;
  for(let a of gs){
   if(n<=3){for(let mask=0;mask<2**N;mask++)cover(n,a,Uint8Array.from({length:N},(_,x)=>(mask>>>x)&1),false)}
   else for(let t=0;t<48;t++)cover(n,a,Uint8Array.from({length:N},()=>rng()&1),false);
   if(n>=3)for(let mask=1;mask<(1<<n)-1;mask++)if(pop(mask)>=2){
    let D=[],G=[];for(let i=0;i<n;i++)((mask&(1<<i))?D:G).push(i);
    partition(n,a,D,G);
   }
  }
 }
 return out;
}
console.log(JSON.stringify(replay()));
