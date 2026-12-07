"use strict";

const fs = require("node:fs");
const path = require("node:path");

function primesThrough(n) {
  const primes = [];
  for (let p = 2; p <= n; p++) {
    let isPrime = true;
    for (let d = 2; d*d <= p; d++) if (p % d === 0) { isPrime = false; break; }
    if (isPrime) primes.push(p);
  }
  return primes;
}

function matchings(size) {
  const output = [];
  function visit(start, chosen, usedRows, usedColumns) {
    if (chosen.length === size) { output.push(chosen.slice()); return; }
    for (let edge = start; edge < 16; edge++) {
      const row = 1 << (edge >> 2), column = 1 << (edge % 4);
      if ((row & usedRows) || (column & usedColumns)) continue;
      chosen.push(edge);
      visit(edge + 1, chosen, usedRows | row, usedColumns | column);
      chosen.pop();
    }
  }
  visit(0, [], 0, 0);
  return output;
}

function disjoint(a,b) { return (a >> 2) !== (b >> 2) && a % 4 !== b % 4; }
function hasTransversal(a,b,c) {
  return a.some(x => b.some(y => disjoint(x,y) &&
    c.some(z => disjoint(x,z) && disjoint(y,z))));
}

function requireEqual(got,expected) {
  if (JSON.stringify(got) !== JSON.stringify(expected)) throw Error(JSON.stringify({got,expected}));
}

function countThreeByThree() {
  // The third matching occupies (0,0),(1,1),(2,2). Each other edge must have
  // an old endpoint in an obstruction. The remaining six edges can introduce
  // at most six further rows and six further columns.
  const size=9, diagonal=[0,10,20], matchings=[];
  const row=e=>Math.floor(e/size), col=e=>e%size;
  const apart=(e,f)=>row(e)!==row(f)&&col(e)!==col(f);
  function extend(start,edges,rows,cols) {
    if(edges.length===3) {matchings.push(edges.slice());return;}
    for(let e=start;e<81;e++) {
      const i=row(e),j=col(e);
      if((i>=3&&j>=3) || (rows&(1<<i)) || (cols&(1<<j)))continue;
      edges.push(e);
      extend(e+1,edges,rows|(1<<i),cols|(1<<j));
      edges.pop();
    }
  }
  extend(0,[],0,0);
  const completes = Array.from({length:81},(_,e)=>Uint8Array.from({length:81},
    (_,f)=>Number(apart(e,f)&&diagonal.some(z=>apart(e,z)&&apart(f,z)))));
  let obstructions=0, noCoincidentColor=0;
  for(const a of matchings) {
    const possible=new Uint8Array(81);
    for(const e of a)for(let f=0;f<81;f++)possible[f]|=completes[e][f];
    for(const b of matchings) {
      if(possible[b[0]]||possible[b[1]]||possible[b[2]])continue;
      obstructions++;
      const equal=(u,v)=>u.every((x,i)=>x===v[i]);
      if(!equal(a,b)&&!equal(a,diagonal)&&!equal(b,diagonal))noCoincidentColor++;
    }
  }
  if(noCoincidentColor!==0)throw Error("three distinct obstructed colors");
  return {board:[9,9],matchings:matchings.length,ordered:matchings.length**2,
          obstructions,withoutTwoIdenticalColors:noCoincidentColor};
}

function verify(w) {
  const diagonal = [0,5,10,15], boards = [];
  for (const [k,l,target] of [[3,3,0],[2,4,6],[2,3,48]]) {
    const setsA = matchings(k), setsB = matchings(l);
    let bad = 0, commonEdgeCounts = [];
    for (const a of setsA) for (const b of setsB) {
      if (hasTransversal(a,b,diagonal)) continue;
      bad++;
      if (k===2 && l===4) commonEdgeCounts.push(b.filter(x=>diagonal.includes(x)).length);
    }
    requireEqual(bad,target);
    if (k===2 && l===4) requireEqual(commonEdgeCounts,[2,2,2,2,2,2]);
    boards.push({sizes:[k,l,4],ordered:setsA.length*setsB.length,obstructed:bad});
  }
  const primes = primesThrough(w.cutoff), fixed = Object.entries(w.other_rows).map(([p,r])=>[Number(p),r]);
  const all = [...fixed.map(([p])=>p),w.donor,...w.primes].sort((a,b)=>a-b);
  requireEqual(all,primes);
  if (fixed.some(([p,r])=> !Number.isInteger(r)|| r<0||r>=p)) throw Error("invalid class");
  const sites = Array.from({length:w.length},(_,i)=>w.interval[0]+i);
  requireEqual(sites.at(-1),w.interval[1]);
  const survivors = pairs => sites.filter(n=>pairs.every(([p,r])=>n%p!==r));
  const donorRows = [...fixed,[w.donor,0]];
  requireEqual(survivors(fixed),w.fixed_survivors);
  requireEqual(survivors(donorRows),w.anchors_after_donor);
  requireEqual(survivors([...donorRows, ...w.primes.map((p,i)=>[p,w.reserve_diagonal[i]])]),[]);
  requireEqual([...w.anchors,...w.extras].sort((a,b)=>a-b),w.fixed_survivors);
  requireEqual(w.anchors.slice().sort((a,b)=>a-b),w.anchors_after_donor);
  if (w.primes.some(p => p*p<=w.length || new Set(w.anchors.map(u=>u%p)).size!==4)) throw Error("reserve");
  const graph = w.extras.map(d=>w.primes.flatMap((p,i)=>w.anchors.flatMap((u,j)=>(d-u)%p===0?[4*i+j]:[])));
  requireEqual(graph,w.extra_matches);
  if (hasTransversal(...graph)) throw Error("unexpected transversal");
  const misses = [0,0,0,0];
  for (const perm of matchings(4)) {
    const rows = perm.map(edge=>{const p=w.primes[edge>>2];return [p,w.anchors[edge%4]%p]});
    misses[survivors([...fixed,...rows]).length]++;
  }
  requireEqual(misses,w.permutation_misses);
  return {boards,threeByThree:countThreeByThree(),cutoff:w.cutoff,fixedRows:fixed.length,length:sites.length,
          fixedSurvivors:survivors(fixed),afterDonor:survivors(donorRows),allPermutationsByMisses:misses};
}

const data = JSON.parse(fs.readFileSync(path.join(__dirname,"cover-613.json"),"utf8"));
console.log(JSON.stringify(verify(data),null,2));
