"use strict";
// Run with node verify.js. No packages, I/O, network or random choices.
const assert = (condition, message) => { if (!condition) throw new Error(message); };
const mod = (x,p) => ((x % p) + p) % p;
const choose2 = n => n*(n-1)/2;

function quadraticMaximum(r,s) {
  const q = r*s;
  let k = 0;
  while ((k+1)*(k+1) <= r*(k+1)+q*(s-1)) ++k;
  return k;
}

function smallFactors() {
  const rows = [];
  const exceptions = [];
  for (let r = 3; r < 13; r += 2) {
    for (let s = 3; s <= r; s += 2) {
      const q = r*s;
      const secondMoment = quadraticMaximum(r,s);
      const union = r+choose2(s);
      const maximum = Math.min(secondMoment,union);
      assert(maximum <= Math.floor(q/3)+5, "small uniform bound");
      if (maximum > Math.floor(q/3)+3) exceptions.push([q,maximum]);
      rows.push({r,s,q,secondMoment,union,upper:maximum});
    }
  }
  assert(JSON.stringify(exceptions) === JSON.stringify([[25,12],[35,15],[49,21]]), "exceptions");
  return rows;
}

function checkDifferenceSet(p, D) {
  const differences = new Set();
  for (const a of D) for (const b of D) {
    if (a === b) continue;
    const d = mod(a-b,p);
    assert(d && !differences.has(d), "repeated nonzero difference");
    differences.add(d);
  }
  assert(differences.size === p-1, "incomplete difference set");
  const k = p*D.length;
  assert(k === quadraticMaximum(p,p) && k*k === p*k+p*p*(p-1), "quadratic equality");
  return {p,D,k};
}

function sevenGraph(symmetric) {
  const p=7, q=49, N=q*q, D=new Set(symmetric?[0,1,3]:[1,2,4]);
  const encode=(a,b)=>p*a+b;
  const split=x=>[Math.floor(x/p),x%p];
  const incoming=Array.from({length:N},()=>[]);
  let nArcs=0, classDiag=0, loops=0;
  for(let l=0;l<q;l++) {
    const [i,j]=split(l);
    const classes=[];
    for(let m=0;m<q;m++) {
      const [u,v]=split(m);
      const value=symmetric? i+j+u+v : i+j-u-v;
      if(D.has(mod(value,p))) classes.push(m);
    }
    assert(classes.length===21,"class degree");
    if(classes.includes(l)) classDiag++;
    for(let x=0;x<q;x++) {
      const [x1,x2]=split(x), source=l*q+x;
      for(const m of classes) {
        const [u,v]=split(m);
        const y=encode(mod(i*u-x1,p),mod(j*v-x2,p)), target=m*q+y;
        incoming[target].push(source);
        if(target===source)loops++;
        nArcs++;
      }
    }
  }
  const common=new Uint8Array(N*N);
  let wedges=0;
  for(let target=0;target<N;target++) {
    const predecessors=incoming[target];
    assert(predecessors.length===21,"incoming degree");
    for(let a=0;a<predecessors.length;a++) {
      if(symmetric)assert(incoming[predecessors[a]].includes(target),"asymmetric edge");
      for(let b=0;b<a;b++) {
        const x=predecessors[b], y=predecessors[a], key=Math.min(x,y)*N+Math.max(x,y);
        assert(x!==y && common[key]===0,"two distinct common outgoing neighbors");
        common[key]=1;
        wedges++;
      }
    }
  }
  assert(symmetric ? classDiag===21&&loops===21 : classDiag===0&&loops===0, "diagonal count");
  assert(nArcs===N*21&&wedges===N*choose2(21),"exhaustive incidence totals");
  let checkedClassPairs=0;
  for(let a=0;a<q;a++)for(let b=0;b<a;b++) {
    const [i,j]=split(a), [k,l]=split(b), differences=new Set();
    for(let m=0;m<q;m++) {
      const [u,v]=split(m), shift=symmetric? u+v : -u-v;
      if(!D.has(mod(i+j+shift,p))||!D.has(mod(k+l+shift,p)))continue;
      const val=encode(mod((i-k)*u,p),mod((j-l)*v,p));
      assert(!differences.has(val),"coordinate-product codegree");
      differences.add(val);
    }
    checkedClassPairs++;
  }
  assert(checkedClassPairs===choose2(q),"all distinct pairs of classes");
  return {relation:symmetric?"symmetric sum":"irreflexive difference",vertices:N,classes:q,independentlyCheckedClassPairs:checkedClassPairs,
    minOutdegree:21,arcs:nArcs,diagonalClasses:classDiag,vertexLoops:loops,
    totalUnorderedDistinctSourcePairs:N*(N-1)/2,sharedNeighborIncidences:wedges,
    maximumDistinctCommonOutgoingNeighbors:1};
}

function run() {
  return {smallOddFactors:smallFactors(),perfectDifferenceSets:[
    checkDifferenceSet(3,[0,1]),checkDifferenceSet(7,[0,1,3]),
    checkDifferenceSet(13,[0,1,3,9]),checkDifferenceSet(31,[0,1,3,8,12,18])],
    explicitSevenGraphs:[sevenGraph(true),sevenGraph(false)]};
}

if (typeof module !== "undefined" && require.main === module) {
  console.log(JSON.stringify(run(),null,2));
}
