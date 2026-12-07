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
