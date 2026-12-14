// Exact BigInt audit for finite raw quartic opposed-reflection bound.
// Synthetic multisets and degree-count profiles are not graph realizations.
function run(){
 const L=12n,L2=L*L,L4=L2*L2;
 const C={path_quartic_identities:0,path_raw_bounds:0,small_path_checks:0,long_path_checks:0,
    multiset_bounds:0,deletion_checks:0,star_graphs:0,projective_plane_graphs:0,
    projective_plane_pair_checks:0,finite_band_profiles:0,positive_corrections:0,
    principal_budget_checks:0};
 function assert(x,msg){if(!x)throw Error(msg)}
 function match(xs,c){const f=new Map();for(let x of xs)f.set(x,(f.get(x)||0n)+1n);
   let s=0n;for(let [x,n] of f){let y=c-x;if(x===y)s+=n%2n;
     else{s+=n>(f.get(y)||0n)?n-(f.get(y)||0n):0n}}
   return s;
 }
 function raw(xs,d){return xs.reduce((s,x)=>s+(d*L2-x*x)**2n,0n)}
 function bound(xs,d){let n=BigInt(xs.length),s=match(xs,-L)+match(xs,L);
   assert(2n*raw(xs,d)>=L4*(2n*(6n*d-9n)*n-(10n*d-17n)*s),"whole raw bound");
   C.multiset_bounds++;
 }
 function path(k,a,sg){return Array.from({length:k},(_,i)=>(a+BigInt(i)*L)*(i%2?-sg:sg))}
 for(let k=1;k<=80;k++)for(let shift of [0n,1n,6n,11n])for(let d of [23n,24n,37n,100n,289n,1000n,10000n])for(let a0 of [3n,5n,11n,50n,120n]){
   let a=a0*L+shift, K=BigInt(k), xs=path(k,a,1n), r=raw(xs,d),t=a+(K-1n)*L/2n,
      v=(K*K-1n)*L2/12n,w240=(K*K-1n)*(3n*K*K-7n)*L4;
   assert(240n*r===K*(240n*(t*t-d*L2+3n*v)**2n+960n*d*L2*v+w240-2160n*v*v),"quartic centering");C.path_quartic_identities++;
   assert(60n*r>=L4*K*(K*K-1n)*(20n*d-(3n*K*K-2n)),"centered lower bound");
   assert(r>=L4*((6n*d-9n)*K-(10n*d-17n)),"path affine bound");C.path_raw_bounds++;
   if(k<=7)C.small_path_checks++;else if(k>=8)C.long_path_checks++;
   bound(xs,d);
 }
 let seed=552;function rnd(n){seed=(1664525*seed+1013904223)>>>0;return seed%n}
 for(let k=0;k<4000;k++){
   let d=BigInt(23+rnd(2000)),xs=[];for(let j=0;j<1+rnd(6);j++)xs.push(...path(1+rnd(18),BigInt(36+rnd(60)),rnd(2)?1n:-1n));
   bound(xs,d);
   for(let j=0;j<1+rnd(10);j++){
     let x=BigInt(rnd(49)-24),old0=match(xs,-L),old1=match(xs,L);xs.push(x);
     let ds0=match(xs,-L)-old0,ds1=match(xs,L)-old1;
     assert((ds0===1n||ds0===-1n)&&(ds1===1n||ds1===-1n),"deletion Lipschitz");
     assert((d*L2-x*x)**2n>=L4*(16n*d-26n),"small root debit");C.deletion_checks++;
   }
   bound(xs,d);
 }
 // Actual spectra of disjoint unions of stars, including all zero roots.
 for(let k=0;k<300;k++){
   let vals=Array.from({length:1+rnd(6)},()=>1+rnd(12)),n=vals.reduce((s,x)=>s+1+x*x,0);
   let xs=vals.flatMap(a=>[BigInt(a)*L,-BigInt(a)*L]);while(xs.length<n)xs.push(0n);
   bound(xs,BigInt(23+rnd(300)));C.star_graphs++;
 }
 // Genuine projective plane incidence graphs over prime fields. B B^T=qI+J,
 // verified by enumerating every point pair on lines. Full spectrum is
 // +/- (q+1) once and +/- sqrt(q) each q^2+q. For q>=23 all roots have
 // magnitude >2, and none are paired by either opposed reflection.
 for(let q of [2,3,5,7,11,23,29,31]){
   let pts=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++)pts.push([1,a,b]);
   for(let a=0;a<q;a++)pts.push([0,1,a]);pts.push([0,0,1]);
   const v=pts.length,counts=new Uint8Array(v*v),deg=Array(v).fill(0);
   for(let line of pts){let S=[];pts.forEach((p,i)=>{if((p[0]*line[0]+p[1]*line[1]+p[2]*line[2])%q===0){S.push(i);deg[i]++}});
     assert(S.length===q+1,"line degree");for(let i of S)for(let j of S)if(i<j)counts[i*v+j]++}
   for(let i=0;i<v;i++){assert(deg[i]===q+1,"point degree");for(let j=i+1;j<v;j++){assert(counts[i*v+j]===1,"unique line");C.projective_plane_pair_checks++}}
   const n=BigInt(2*v),d=BigInt(q+1),Q=BigInt(q);
   const m=n-1n,Fscaled=(d-d*d)**2n+(n-2n)*(d-Q)**2n;
   // Nonprincipal raw spectral energy ledger equals exact regular trace ledger.
   assert(Fscaled===d*(d-1n)*(n-d*(d-1n)),"projective incidence fourth trace");
   if(d>=23n)assert(2n*Fscaled>=2n*(6n*d-9n)*m-(10n*d-17n)*2n*m,"nonprincipal raw bound");
   C.projective_plane_graphs++;
 }
 for(let d=23n;d<=10023n;d++)for(let eta of [0n,1n]){
   let N=d*d+d/2n+eta,k2=2n*N-2n*d*d-d,H=4n*d*d*(d-1n)-N*(2n*d+1n);
   assert(H>=0n,"surplus coefficient");
   const P=(36n-20n*k2)*d*d+(50n*k2-267n)*d+360n-27n*k2;
   assert(P===40n*((6n*d-9n)*(N-1n)-d*(d-1n)*(N-d*(d-1n)))-18n*(10n*d-17n)*N,"finite rearrangement");C.finite_band_profiles++;
   if(k2<=1n){assert(P>0n,"strict band correction");C.positive_corrections++}
   for(let h of [0n,1n,N/4n,N/2n,N]){
     let principalNum=((d*N+h)**2n-d*N*N)**2n;
     let lowerNum=(d*d-d)**2n*N**4n+4n*d*d*(d-1n)*h*N**3n;
     assert(principalNum>=lowerNum,"Perron square bound");
     let all=d*N*(d-1n)+(2n*d+1n)*h;
     assert(all*N**4n-principalNum<=(d*(d-1n)*(N-d*(d-1n))*N-H*h)*N**3n,"finite energy cap");C.principal_budget_checks++;
   }
 }
 return C;
}

console.log(JSON.stringify(run(),null,2));
