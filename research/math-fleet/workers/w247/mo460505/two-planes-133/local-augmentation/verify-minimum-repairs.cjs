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
  return search(options.slice(),limit);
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
    if(options.length>=R.length) {
      admittedPositiveTest.count++;
      assert(!hasImprovement(options,R.length),'improving support '+R);
    }
  }
  return {sourceDesign:data.source_design,budget,candidateCounts:histogram,connectedBySize,admittedPositiveTest};
}
const packet=JSON.parse(fs.readFileSync(path.join(__dirname,'minimum-repairs.json'),'utf8'));
const key=row=>row.slice().sort((a,b)=>a-b).join(',');
const canonical=rows=>rows.map(key).sort().join(';');
function verifyFullCatalogue(rows) {
  assert.equal(rows.length,143);
  const covered=new Set();
  for(const row of rows) {
    assert.equal(row.length,6); assert.equal(new Set(row).size,6);
    for(let a=1;a<6;a++) for(let b=0;b<a;b++) {
      const id=key([row[a],row[b]]); assert(!covered.has(id)); covered.add(id);
    }
  }
  assert.equal(covered.size,2145);
}
const receipt=[];
for(const entry of packet) {
  const i=entry.sourceDesign, data=JSON.parse(fs.readFileSync(path.join(__dirname,'..','design-'+i+'.json'),'utf8'));
  const del=new Set(entry.remove_from_displayed_to_reconstruct_catalogue.map(key));
  const catalogue=data.direction_blocks.filter(b=>!del.has(key(b))).concat(entry.restore_into_displayed_to_reconstruct_catalogue);
  verifyFullCatalogue(catalogue);
  const catalogKeys=new Set(catalogue.map(key)), g=[0,...entry.section_stabilizing_permutation];
  const image=rows=>rows.map(r=>r.map(x=>g[x]));
  assert.equal(canonical(image(catalogue)),canonical(catalogue));
  assert.equal(key(data.section.map(x=>g[x])),key(data.section));
  assert(g.every((x,k)=>g[g[x]]===k));
  const variants=entry.variants.map(v=>data.direction_blocks.filter((r,j)=>!v.remove_displayed_row_indices.includes(j)).concat(v.insert_rows));
  const codes=variants.map(canonical);
  assert.equal(new Set(codes).size,6);
  for(const v of variants) {
    assert.equal(v.length,133);
    assert.equal(v.filter(r=>catalogKeys.has(key(r))).length,130);
    const covered=new Set();
    for(const r of v) for(let a=1;a<6;a++) for(let b=0;b<a;b++) {
      const k=key([r[a],r[b]]); assert(!covered.has(k)); covered.add(k);
    }
    const S=new Set(data.section);
    assert.equal(v.filter(r=>r.filter(x=>S.has(x)).length===3).length,26);
    assert.equal(v.filter(r=>r.filter(x=>S.has(x)).length===2).length,0);
  }
  const classes=[],seen=new Set();
  for(let j=0;j<6;j++) if(!seen.has(j)) {
    const orbit=[], V=variants[j]; let rows=V;
    for(let t=0;t<3;t++) {
      const k=codes.indexOf(canonical(rows)); assert(k>=0); seen.add(k); orbit.push(k); rows=image(rows);
    }
    assert.equal(new Set(orbit).size,3);
    classes.push({orbit,check:verify({...data,direction_blocks:variants[j]},6)});
  }
  assert.equal(classes.length,2);
  receipt.push({sourceDesign:i,classes});
}
process.stdout.write(JSON.stringify(receipt,null,2)+'\n');
