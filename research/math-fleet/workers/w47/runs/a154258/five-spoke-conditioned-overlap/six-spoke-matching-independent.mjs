// Independently enumerates the six K6 factorizations by combinations,
// verifies rank boundaries by threshold-tail sums, and computes each
// matching union by direct inclusion-exclusion.
import {readFileSync} from "node:fs";
const prior=readFileSync(new URL("./shared-square-two-phase-replay.mjs",import.meta.url),"utf8");
const raw=JSON.parse(prior.match(/const raw=(.*);/)[1]);
const fifth=prior.match(/const fifth="([^"]+)"/)[1];
const receipt=JSON.parse(readFileSync(new URL("./six-spoke-matching-receipt.json",import.meta.url),"utf8"));
function independentlyCheck(raw,fifth,receipt){
 const V=[7,11,13,17,19,23,29,31];
 function combos(xs,k){if(k===0)return [[]];if(k>xs.length)return [];return xs.flatMap((x,i)=>combos(xs.slice(i+1),k-1).map(y=>[x,...y]))}
 const p=x=>x.reduce((a,b)=>a*BigInt(b),1n),key=x=>x.join(","),diff=(x,y)=>x.filter(q=>!y.includes(q));
 const R=new Map(),assert=(x,m)=>{if(!x)throw Error(m)};
 for(let k=2;k<=5;k++){let a=(k===5?fifth:raw[k]).split(",").map(BigInt);combos(V,k).forEach((s,i)=>R.set(key(s),a.slice(2*i,2*i+2)))}
 // Different formula for the floor-log sum, by summing threshold tails.
 function floorLogSum(h,n){let z=0n;for(let t=2n;t<=h*n+1n;t*=2n){let i=(t-1n+h-1n)/h;if(i<1n)i=1n;z+=n-i+1n}return z}
 for(let row of receipt.ranks){let D=p(row.U),P=p(row.U.map(q=>q-1)),r=row.caps.map(BigInt);assert(String(D)===row.D&&String(P)===row.phi,"D/phi");for(let i=0;i<2;i++){let h=D*BigInt(i?6:2),B=(BigInt(i?14:7)*P+BigInt(i?1280:640))/10n;assert(floorLogSum(h,r[i])<=B&&floorLogSum(h,r[i]+1n)>B,"cap boundary")}R.set(key(row.U),r)}
 let results=[],partitions=0,allocations=0,endpointChecks=0;
 for(let parity=0;parity<2;parity++){
  let E=parity?[1,0,1,0,0,0,1,0]:[1,0,1,0,1,1,1,0],low=null,lim=null,n=0;
  for(let U of combos(V,6)){
   const pairs=combos(U,2),high=[3,4,5,6].flatMap(k=>combos(U,k));
   const perfect=combos(pairs,3).filter(g=>new Set(g.flat()).size===6);
   const F=combos(perfect,5).filter(g=>new Set(g.flat().map(key)).size===15);
   assert(F.length===6,"factorization count");partitions+=F.length;
   let active=U.filter(q=>E[V.indexOf(q)]),worst=42;
   for(let mask=0;mask<2**active.length;mask++){
    n++;allocations++;const A=new Map(U.map(q=>[q,q])),B=new Map(A);
    active.forEach((q,i)=>{let X=mask>>i&1?A:B;X.set(q,q-1)});
    const grid=(M,T)=>p(T.map(q=>M.get(q))),N=grid(A,U)+grid(B,U);
    // Inclusion-exclusion independently computes the union of the three
    // disjoint support events. All eight endpoint allocations are tested.
    const cost=new Map();
    for(let g of perfect){let max=0n;for(let m=0;m<8;m++){endpointChecks++;let z=0n;for(let phase=0;phase<2;phase++){let M=phase?B:A;for(let k=1;k<=3;k++)for(let J of combos([0,1,2],k)){let T=J.flatMap(i=>g[i]),r=J.map(i=>{let [a,b]=R.get(key(g[i]));return a+(((m>>i&1)===phase)?b:0n)});z+=(k%2?1n:-1n)*p(r)*grid(M,diff(U,T))}}if(z>max)max=z}cost.set(g.map(key).join(";"),max)}
    let base=F.map(g=>g.reduce((z,J)=>z+cost.get(J.map(key).join(";")),0n)).reduce((a,b)=>a<b?a:b);
    let H=high.map(T=>{let [r,s]=R.get(key(T)),a=grid(A,diff(U,T)),b=grid(B,diff(U,T));return r*(a+b)+s*(a>b?a:b)}).sort((a,b)=>a>b?-1:a<b?1:0);
    let C=base+H.slice(0,11).reduce((a,b)=>a+b,0n);
    assert(N>C,"11 higher groups");if(!low||(N-C)*low[1]<low[0]*N){low=[N-C,N];lim={U,mask}}
    let k=0,sum=base;while(k<H.length&&sum+H[k]<N)sum+=H[k++];worst=Math.min(worst,k);
   }
   let row=receipt.results[parity].rows.find(x=>key(x.U)===key(U));assert(row.minHigher===worst,"per-tuple cap");
  }
  assert(n===receipt.results[parity].allocations,"allocations");
  function gcd(a,b){return b?gcd(b,a%b):a}let g=gcd(...low);
  results.push({parity:parity?"odd":"even",minElevenMargin:`${low[0]/g}/${low[1]/g}`,lim,allocations:n});
 }
 return {rankBoundaryChecks:56,partitions,allocations,endpointChecks,results};
}
console.log(JSON.stringify(independentlyCheck(raw,fifth,receipt),null,2));
