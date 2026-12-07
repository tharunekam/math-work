"use strict";
// Node 18+. Enumerate every background on eleven sites. Test gap pruning,
// prefix locality, mixed Sidonicity and exact ordinary triple multiplicities.
function demand(ok,msg){if(!ok)throw Error(msg);}
function tuples(A,h){
  const by=new Map();
  function visit(i,left,sum,vs){
    if(!left){const bucket=by.get(sum)||[];bucket.push(vs);by.set(sum,bucket);return;}
    for(let j=i;j<A.length;++j)visit(j,left-1,sum+A[j],vs.concat(A[j]));
  }
  visit(0,h,0,[]);return by;
}
function unique(A,h){return [...tuples(A,h).values()].every(x=>x.length===1);}
function gaps(A){const D=new Set();for(const b of A)for(const a of A)if(b>a)D.add(b-a);return D;}
function purge(P,D){
  const removed=new Set();
  for(const b of P)for(const a of P)if(b>a&&D.has(b-a))removed.add(b);
  for(const bucket of tuples(P,2).values())
    for(let i=0;i<bucket.length;++i)for(let j=0;j<i;++j)
      removed.add(Math.max(...bucket[i],...bucket[j]));
  return P.filter(n=>!removed.has(n));
}
function tests(){
  const F=[2,9,35,138], D=gaps(F), bg=Array.from({length:11},(_,i)=>i+1);
  demand(unique(F,3),"ordinary skeleton");
  let parents=0,scannedPairs=0,scannedTriples=0,uniquePureTriples=0,nonuniquePureTriples=0;
  let mixedAmbiguous=0,exactSubsequences=0,prefixTests=0;
  for(let mask=0;mask<(1<<bg.length);++mask){
    const P=bg.filter((_,i)=>mask&(1<<i)),B=purge(P,D);
    for(let t=0;t<=bg.length;++t){
      demand(JSON.stringify(purge(P.filter(n=>n<=t),D))===JSON.stringify(B.filter(n=>n<=t)),"prefix-local");
      ++prefixTests;
    }
    demand(unique(B,2)&&[...gaps(B)].every(v=>!D.has(v)),"background gaps");
    const A=B.map(b=>4*b).concat(F.map(f=>4*f+1)).sort((a,b)=>a-b);
    const pairs=tuples(A,2), triples=tuples(A,3), rawTrips=tuples(B,3);
    demand([...pairs.values()].every(xs=>xs.length===1),"whole Sidon");
    scannedPairs+=pairs.size;
    for(const [s,xs] of triples){
      scannedTriples+=xs.length;
      for(const x of xs)demand(x.filter(v=>v%4===1).length===s%4,"colour tag");
      if(s%4===0){
        demand(xs.length===rawTrips.get(s/4).length,"global pure multiplicity");
        if(xs.length===1)++uniquePureTriples;else nonuniquePureTriples+=xs.length;
      } else if(s%4===3){
        demand(xs.length===1,"exact tagged subrow");++exactSubsequences;
      } else if(xs.length>1) mixedAmbiguous+=xs.length;
    }
    ++parents;
  }
  return {parents,prefixTests,scannedPairs,scannedTriples,uniquePureTriples,nonuniquePureTriples,mixedAmbiguous,exactSubsequences};
}
function separation(){
  const blocks=[],ps=[7,17,43,113];
  for(const p of ps){
    const low=60000*p**3,span=4001*p**2;
    blocks.push(Array.from({length:p},(_,i)=>low+i*span+(3*i*i+11*i)%p));
  }
  let radii=0,within=0,cross=0;
  for(let x=1;x<=2e12;x=Math.ceil(x*1.09)+1){
    const small=[],large=[];for(let i=0;i<ps.length;++i){if(ps[i]**3<=x)small.push(i);else large.push(i);}
    const smallCount=small.reduce((n,i)=>n+blocks[i].length,0);
    let upper=smallCount*(smallCount-1)/2,observed=0;
    for(let i=0;i<ps.length;++i){
      const A=blocks[i],p=ps[i];
      if(large.includes(i))upper+=p*Math.floor(x/(4000*p*p));
      for(let j=0;j<i;++j)for(const a of A)for(const b of blocks[j])if(a-b<=x){
        demand(!large.includes(i),"cross threshold");++cross;++observed;
      }
      for(let k=0;k<A.length;++k)for(let l=0;l<k;++l)if(A[k]-A[l]<=x){++within;++observed;}
    }
    demand(observed<=upper,"finite difference envelope");++radii;
  }
  return {radii,withinBlockPairChecks:within,crossBlockPairChecks:cross};
}
function run(){return {ordinary:tests(),differenceGeometry:separation()};}
console.log(JSON.stringify(run(),null,2));
