#!/usr/bin/env node
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');

function listCandidates(data, budget) {
  const rows=data.direction_blocks, section=new Set(data.section);
  const owner=new Int16Array(67*67).fill(-1), fixed=new Set();
  const key=row=>row.slice().sort((a,b)=>a-b).join(',');
  const original=new Set(rows.map(key));
  rows.forEach((row,i)=>{
    if(row.filter(x=>section.has(x)).length===3) fixed.add(i);
    for(let a=1;a<6;a++) for(let b=0;b<a;b++) {
      const first=67*row[a]+row[b], second=67*row[b]+row[a];
      assert.equal(owner[first],-1);
      owner[first]=owner[second]=i;
    }
  });
  assert.equal(fixed.size,26);
  assert.equal(rows.length,133);
  const flags=new Uint8Array(rows.length), owners=[], partial=[], candidates=[];
  const histogram=Array(budget+1).fill(0);
  function generate(start, hasSectionPoint) {
    if(partial.length===6) {
      if(!original.has(key(partial))) {
        histogram[owners.length]++;
        candidates.push({points:partial.slice(), owners:owners.slice().sort((a,b)=>a-b)});
      }
      return;
    }
    for(let x=start;x<=66-(5-partial.length);x++) {
      if(hasSectionPoint && section.has(x)) continue;
      const mark=owners.length;
      let ok=true;
      for(const y of partial) {
        const i=owner[67*x+y];
        if(i<0 || flags[i]) continue;
        if(fixed.has(i) || owners.length===budget) { ok=false; break; }
        flags[i]=1; owners.push(i);
      }
      if(ok) {
        partial.push(x);
        generate(x+1,hasSectionPoint || section.has(x));
        partial.pop();
      }
      while(owners.length>mark) flags[owners.pop()]=0;
    }
  }
  generate(1,false);
  return {candidates,histogram};
}
const mask=xs=>xs.reduce((v,i)=>v|(1n<<BigInt(i)),0n);
function hasImprovement(options, limit) {
  function compatible(a,b) {
    const common=a&b;
    return !(common&(common-1n));
  }
  function search(available,need) {
    if(need===0) return true;
    while(available.length>=need) {
      const next=available.pop();
      if(search(available.filter(x=>compatible(x,next)),need-1)) return true;
    }
    return false;
  }
  return search(options.slice(),limit+1);
}
function verify(data,budget) {
  const {candidates,histogram}=listCandidates(data,budget);
  const byOwners=new Map(), index=Array.from({length:133},()=>[]);
  const supports=new Map();
  for(const {points,owners} of candidates) {
    const id=mask(owners);
    if(!byOwners.has(id)) {
      byOwners.set(id,[]);
      supports.set(id,owners);
      const entry={id,owners};
      for(const i of owners) index[i].push(entry);
    }
    byOwners.get(id).push(mask(points));
  }
  assert.equal(histogram[0],0);
  const connectedBySize={}, admittedPositiveTest={count:0,largestOptionPool:0};
  for(const [id,R] of supports) {
    connectedBySize[R.length]=(connectedBySize[R.length]||0)+1;
    if(R.length<budget) {
      for(const i of R) for(const edge of index[i]) {
        const next=id|edge.id;
        if(supports.has(next)) continue;
        const union=[...R,...edge.owners.filter(x=>!R.includes(x))];
        if(union.length<=budget) supports.set(next,union.sort((a,b)=>a-b));
      }
    }
    const options=[];
    function collect(i,bits) {
      if(i===R.length) {
        const group=byOwners.get(bits);
        if(group) options.push(...group);
        return;
      }
      collect(i+1,bits);
      collect(i+1,bits|(1n<<BigInt(R[i])));
    }
    collect(0,0n);
    admittedPositiveTest.largestOptionPool=Math.max(admittedPositiveTest.largestOptionPool,options.length);
    if(options.length>R.length) {
      admittedPositiveTest.count++;
      assert(!hasImprovement(options,R.length),'improving support '+R);
    }
  }
  return {sourceDesign:data.source_design,budget,candidateCounts:histogram,connectedBySize,admittedPositiveTest};
}
const receipt=[2,3].map(i=>verify(JSON.parse(fs.readFileSync(path.join(__dirname,'..','design-'+i+'.json'),'utf8')),6));
process.stdout.write(JSON.stringify(receipt,null,2)+'\n');
