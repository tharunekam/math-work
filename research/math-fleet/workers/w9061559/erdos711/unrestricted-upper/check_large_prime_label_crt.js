"use strict";
function audit(){
 const primesSets=[[7,11,13,17,19,23],[37,41,43,47,53,59],[3,5,7,11,13,17]];
 let seed=0x71174ad>>>0;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
 function assert(x,msg){if(!x)throw Error(msg)}
 function mod(a,p){let b=a%p;return b<0n?b+p:b}
 function choose(n,k){if(n<k)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-i+1)/BigInt(i);return r}
 function subsets(a,t,fn,at=0,acc=[]){if(acc.length===t){fn(acc);return}for(let j=at;j<=a.length-(t-acc.length);j++){acc.push(a[j]);subsets(a,t,fn,j+1,acc);acc.pop()}}
 const c={seed:"0x71174ad",families:0,rows:0,phaseLabels:0,incidences:0,siteMoments:0,eligibleTupleTests:0,distinctTupleChecks:0,strictSpanCases:0,windowGroups:0,windowStarts:0,windowIncidenceChecks:0,windowIdentityChecks:0,scaledRows:0,hugeOffsetFamilies:0,negativeControls:0,failures:0};
 for(let rep=0;rep<360;rep++){
  const ps=primesSets[rep%3],X=100+rnd(151),L=6+rnd(15),H=X*L;
  const base=(rep%5===0?-(10n**85n):BigInt(rnd(20001)-10000));if(rep%5===0)c.hugeOffsetFamilies++;
  const used=new Set,rows=[],labels=new Map;
  for(let trial=0;trial<28;trial++){
   const p=ps[rnd(ps.length)],qs=[];for(let q=1;q*p<=X;q++)if(2*p*q>X&&!used.has(p*q))qs.push(q);
   if(!qs.length)continue;const q=qs[rnd(qs.length)],d=p*q;used.add(d);
   const gap=H-(L-1)*d;assert(gap>=p,"range");
   const a=BigInt(rnd(3));let start=base+BigInt(rnd(gap));start+=mod(a-start,BigInt(p));if(start>base+BigInt(gap-1))start-=BigInt(p);
   assert(start>=base&&start+BigInt((L-1)*d)<base+BigInt(H),"window");
   const residue=mod(start,BigInt(p));const key=p+":"+residue;
   const points=Array.from({length:L},(_,j)=>start+BigInt(j*d));
   rows.push({p,q,d,start,residue,key,points});if(!labels.has(key))labels.set(key,[]);labels.get(key).push(rows[rows.length-1]);
  }
  c.families++;c.rows+=rows.length;c.phaseLabels+=labels.size;c.incidences+=rows.length*L;
  const at=new Map;for(const r of rows)for(const u of r.points){if(!at.has(u))at.set(u,new Set);at.get(u).add(r.key)}
  for(const [u,set] of at){let seen=new Set;for(const g of set){const p=Number(g.split(":")[0]);assert(!seen.has(p),"two residues");seen.add(p);assert(mod(u,BigInt(p))===BigInt(g.split(":")[1]),"label incidence")}}
  for(let t=2;t<=5;t++){
   const primes=[...new Set(rows.map(r=>r.p))].sort((a,b)=>a-b);
   if(primes.length<t||primes.slice(0,t).reduce((a,b)=>a*BigInt(b),1n)<=BigInt(H-1))continue;
   c.strictSpanCases++;
   let total=0n,moment=0n;const tuples=new Map;
   for(const [u,ss] of at){const z=ss.size;total+=BigInt(z);moment+=choose(z,t);c.siteMoments++;
    subsets([...ss].sort(),t,arr=>{const key=arr.join("|");assert(!tuples.has(key),"CRT multiple sites");tuples.set(key,u);c.eligibleTupleTests++});
   }
   assert(moment===BigInt(tuples.size),"moment identity");assert(moment<=choose(labels.size,t),"moment upper");c.distinctTupleChecks+=tuples.size;
   const s=BigInt(at.size),ex=total-BigInt(t-1)*s;
   if(ex>0n){let fact=1n;for(let i=1;i<=t;i++)fact*=BigInt(i);assert(ex**BigInt(t)<=fact*moment*s**BigInt(t-1),"moment convexity");assert(ex**BigInt(t)<=BigInt(labels.size)**BigInt(t)*s**BigInt(t-1),"moment bound")}
  }
  for(const rs of labels.values()){
   const ell=rs.length;if(L<2*ell)continue;
   const Y=Math.floor(X/rs[0].p),W=Y*ell;
   const normalized=rs.map(r=>r.points.map(u=>{assert((u-r.residue)%BigInt(r.p)===0n,"division");return (u-r.residue)/BigInt(r.p)}));
   const origin=normalized[0][0],site=new Set(normalized.flat().map(v=>Number(v-origin)));
   const bounds=normalized.map((arr,i)=>{let a=Number(arr[0]-origin),e=rs[i].q;return [a+(ell-1)*e-W+1,a+(L-ell)*e]});
   let min=Math.min(...bounds.map(b=>b[0])),max=Math.max(...bounds.map(b=>b[1])),counts=Array(rs.length).fill(0);
   let directTotal=0;for(let w=min;w<=max;w++){
    let elig=0;for(let i=0;i<rs.length;i++){let hits=normalized[i].filter(x=>{let v=Number(x-origin);return v>=w&&v<w+W}).length;
     const yes=hits>=ell;assert(yes===(w>=bounds[i][0]&&w<=bounds[i][1]),"window eligibility");if(yes){elig++;counts[i]++}c.windowIncidenceChecks++;
    }
    let occupied=0;for(const v of site)if(v>=w&&v<w+W)occupied++;assert(elig<=occupied,"trivial local Hall");directTotal+=elig;c.windowStarts++;
   }
   for(let i=0;i<rs.length;i++){const e=rs[i].q;assert(counts[i]===W+(L-2*ell+1)*e,"window count");assert(4*counts[i]>=L*Y,"window lower");c.windowIdentityChecks++}
   assert(W*site.size>=directTotal&&4*ell*site.size>=L*rs.length,"group expansion");
   c.windowGroups++;c.scaledRows+=rs.length;
  }
 }
 // Dense, deliberately overlapping prime-power examples. All six moduli lie in [64,128).
 c.primePowerFamilies=0;c.primePowerTupleChecks=0;c.positiveMomentsByOrder={2:0,3:0,4:0,5:0};
 for(let rep=0;rep<24;rep++){
  const Q=[64,81,121,125,67,71],X=512,L=8,H=X*L;
  const origin=-(10n**85n)+BigInt(rep*1234);
  const occ=new Map,seenD=new Set;
  for(let i=0;i<Q.length;i++){const q=Q[i],d=q*Math.floor(X/q);assert(d>X/2&&d<=X&&!seenD.has(d),"distinct power direction");seenD.add(d);
   const a=mod(origin,BigInt(q)),key=q+":"+a;
   for(let j=0;j<L;j++){let u=origin+BigInt(j*d);assert(u-origin<BigInt(H),"power span");if(!occ.has(u))occ.set(u,new Set);occ.get(u).add(key)}
  }
  c.primePowerFamilies++;
  for(let t=2;t<=5;t++){const seen=new Set;let moment=0n;
   for(const ss of occ.values()){moment+=choose(ss.size,t);subsets([...ss].sort(),t,arr=>{let product=arr.reduce((v,k)=>v*BigInt(k.split(":")[0]),1n);assert(product>BigInt(H-1),"power product");let key=arr.join("|");assert(!seen.has(key),"power CRT uniqueness");seen.add(key);c.primePowerTupleChecks++})}
   assert(moment===BigInt(seen.size)&&moment===choose(Q.length,t),"nonvacuous power moment");c.positiveMomentsByOrder[t]+=Number(moment);
  }
 }
 // Exact group-size dyadic selection and exponent-free inequalities, including phase labels.
 c.groupSizeBinChecks=0;c.groupBalanceChecks=0;c.residualChecks=0;c.residualCovered=0;c.residualUncovered=0;c.uncoveredLargePrimeCounts={0:0,1:0,2:0};
 for(let rep=0;rep<3000;rep++){
   const counts=Array.from({length:1+rnd(30)},()=>1+rnd(500)),total=counts.reduce((a,b)=>a+b,0),bins=new Map;
   for(const x of counts){let R=1;while(2*R<=x)R*=2;if(!bins.has(R))bins.set(R,[]);bins.get(R).push(x)}
   let best=[0,[]];for(const b of bins)if(b[1].reduce((a,b)=>a+b,0)>best[1].reduce((a,b)=>a+b,0))best=b;
   const [R,g]=best,m=g.reduce((a,b)=>a+b,0),G=g.length;
   assert(m*bins.size>=total,"dyadic density selection");c.groupSizeBinChecks++;
   assert(g.every(x=>x>=R&&x<2*R)&&R*G<=m&&m<2*R*G,"dyadic groups");
   assert(BigInt(R)*BigInt(G)**3n<=BigInt(m)*BigInt(G)**2n,"weighted group bound");c.groupBalanceChecks++;
 }
 // Exact factorization residual: medium divisor [1/14,10/37],
 // or prime power in [10/37,18/37]; only nearly balanced two-prime residual.
 function factor(n){let z=n,f=[];for(let p=2;p*p<=z;p++)while(z%p===0){f.push(p);z/=p}if(z>1)f.push(z);return f}
 const ns=Array.from({length:5000},(_,i)=>i+2);for(let i=0;i<1500;i++)ns.push(2+rnd(10000000));
 ns.push(101*103*107,101*101*103,1009*1013*1019,97*1009*1013,1009*1013);
 for(const n of ns){
   const N=BigInt(n),N10=N**10n,N18=N**18n,N19=N**19n,fs=factor(n),divs=new Set([1]),powers=[];
   for(let i=0;i<fs.length;){let p=fs[i],j=i;while(j<fs.length&&fs[j]===p)j++;let old=[...divs],q=1;for(let k=i;k<j;k++){q*=p;powers.push(q);for(const v of old)divs.add(v*q)}i=j}
   const medium=[...divs].some(v=>BigInt(v)**14n>=N&&BigInt(v)**37n<=N10);
   const large=powers.some(v=>BigInt(v)**37n>=N10&&BigInt(v)**37n<=N18);
   c.residualChecks++;if(medium||large){c.residualCovered++;continue}
   c.residualUncovered++;let r=1,j=0;for(const p of fs){if(BigInt(p)**14n<N)r*=p;else{assert(BigInt(p)**37n>N18,"remaining prime exceeds upper exponent");j++}}
   assert(BigInt(r)**14n<N&&j<=2,"two-prime residual");if(j===2){assert(BigInt(r)**37n<N,"balanced cofactor");for(const p of fs)if(BigInt(p)**14n>=N)assert(BigInt(p)**37n<N19,"balanced upper prime")}if(j===1){for(const p of fs)if(BigInt(p)**14n>=N)assert(BigInt(p)**14n>N**13n,"one large prime")}c.uncoveredLargePrimeCounts[j]++;
 }


 // Non-strict CRT multiplicity: explicit actual integer APs in a single window,
 // including tuples of labels realized at more than one site.
 c.nonStrictFamilies=0;c.nonStrictMoments=0;c.nonStrictTupleChecks=0;c.repeatedTuples=0;c.maxTupleMultiplicity=0;
 for(let rep=0;rep<64;rep++){
   const Q=[4,5,7],X=120,L=8,H=X*L,D=[[64,68],[65,70],[77,84]];
   const origin=rep%2?10n**85n:BigInt(-rep*1549),occ=new Map,seenD=new Set;
   for(let i=0;i<Q.length;i++)for(let v=0;v<2;v++){
    const q=Q[i],d=D[i][v],a=origin+BigInt(140*v);assert(d%q===0&&d>X/2&&d<=X&&!seenD.has(d),"nonstrict direction");seenD.add(d);
    const key=q+":"+mod(a,BigInt(q));
    for(let j=0;j<L;j++){let u=a+BigInt(j*d);assert(u-origin>=0n&&u-origin<BigInt(H),"nonstrict span");if(!occ.has(u))occ.set(u,new Set);occ.get(u).add(key)}
   }
   c.nonStrictFamilies++;
   for(let t=2;t<=3;t++){
    const tup=new Map;let moment=0n,total=0n;
    for(const [u,ss] of occ){moment+=choose(ss.size,t);total+=BigInt(ss.size);subsets([...ss].sort(),t,arr=>{const key=arr.join("|"),p=arr.reduce((v,k)=>v*BigInt(k.split(":")[0]),1n);if(!tup.has(key))tup.set(key,{product:p,sites:[]});tup.get(key).sites.push(u);c.nonStrictTupleChecks++})}
    let exact=0n;for(const {product,sites} of tup.values()){
      exact+=BigInt(sites.length);assert(BigInt(sites.length)<=1n+BigInt(H-1)/product,"actual tuple multiplicity");
      assert(sites.every(u=>(u-sites[0])%product===0n),"CRT difference");
      if(sites.length>1)c.repeatedTuples++;c.maxTupleMultiplicity=Math.max(c.maxTupleMultiplicity,sites.length);
    }
    assert(exact===moment,"moment count");
    const P=4n,pow=P**BigInt(t),numer=pow+BigInt(H),G=3n,site=BigInt(occ.size),ex=total-BigInt(t-1)*site;
    assert(moment*pow<=numer*choose(Number(G),t),"nonstrict capacity");
    if(ex>0n)assert(ex**BigInt(t)*pow<=numer*G**BigInt(t)*site**BigInt(t-1),"nonstrict power mean");
    c.nonStrictMoments++;
   }
 }
 // Whole-window eligibility for the conditional prime-width input.
 c.primeWindowFamilies=0;c.primeWindowStarts=0;c.primeWindowChecks=0;c.primeWindowIdentityChecks=0;
 for(let rep=0;rep<60;rep++){
  const Y=53,ds=[29,31,37,41,43,47,53].slice(0,2+rnd(6)),H=Y*ds.length,L=8*ds.length+4+rnd(5);
  const rows=ds.map(e=>{let a=rnd(2000)-1000;return {e,a,last:a+(L-1)*e,sites:Array.from({length:L},(_,j)=>a+j*e)}});
  const site=new Set(rows.flatMap(r=>r.sites)),counts=rows.map(r=>0);
  const lo=Math.min(...rows.map(r=>r.a)),hi=Math.max(...rows.map(r=>r.last-H+1));
  for(let w=lo;w<=hi;w++){
   let elig=0;
   for(let i=0;i<rows.length;i++){let r=rows[i];if(w<r.a||w+H-1>r.last)continue;
    counts[i]++;elig++;let hit=r.sites.filter(u=>u>=w&&u<w+H).length;
    // Every congruent point in the whole window belongs to the actual finite row.
    let all=0;for(let u=w;u<w+H;u++)if((u-r.a)%r.e===0){all++;assert(r.sites.includes(u),"contained prime window")};
    assert(all===hit&&hit>=ds.length,"prime eligibility and local Hall");c.primeWindowChecks++;
   }
   let occ=0;for(const u of site)if(u>=w&&u<w+H)occ++;
   assert(elig<=occ,"whole-window support");c.primeWindowStarts++;
  }
  for(let i=0;i<rows.length;i++){assert(counts[i]===(L-1)*rows[i].e-H+2&&4*counts[i]>=L*Y,"whole-window count");c.primeWindowIdentityChecks++}
  assert(4*H*site.size>=L*Y*rows.length,"conditional group support");c.primeWindowFamilies++;
 }
 // Rational exponents in the stronger theorem.
 assert(9*(2*37+10)===7*4*(37-10),"b=10/37 balance");
 assert(97*37<12*300&&8*37<12*25,"t4 and t3 interior maxima");
 assert(9*37<12*28,"medium first term 9/28 < 12/37");
 assert(3*18*3>4*37,"balanced strict 3-wise product");
 c.refinedExponentChecks=4;

 // Strict product condition cannot be replaced by <=; noncoprime labels cannot use product.
 assert([0n,6n].every(u=>u%2n===0n&&u%3n===0n),"strictness control");c.negativeControls++;
 assert([0n,12n].every(u=>u%4n===0n&&u%6n===0n),"coprime control");c.negativeControls++;
 assert(4*33*21>100*21+4*100+8*33,"lower beta margin"); // 4*.33 > 1+(4+8*.33)/21
 assert(3*45*6>100*6+100+2*45,"t3 margin");
 assert(2*66*15>100*15+2*100+4*66,"t2 margin");
 c.exponentMarginChecks=3;
 c.scope="Exact BigInt CRT, group scaling and window identities, finite arithmetic only; no native Lean or asymptotic verification.";
 return c
}
console.log(JSON.stringify(audit(),null,2));
