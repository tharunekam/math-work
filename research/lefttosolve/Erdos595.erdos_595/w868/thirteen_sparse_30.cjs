#!/usr/bin/env node
"use strict";
// Exhaust the independent-four branch from the frozen, already complete nine-core table.
// Usage: node thirteen_sparse_30.cjs path/to/tables/cores-9.json
const fs = require("node:fs");
const crypto = require("node:crypto");

function blockerSearch(word) {
  const bit = i => 1 << i;
  const pop = x => { let n = 0; for (; x; x &= x-1) ++n; return n; };
  const rows = Array(9).fill(0);
  let edges = 0;
  for (let j=1; j<9; ++j) for (let i=0; i<j; ++i) {
    if (Math.floor(word / 2**(j*(j-1)/2+i)) % 2) {
      rows[i] |= bit(j); rows[j] |= bit(i); ++edges;
    }
  }
  const colours = [0,0,0,0], partitions = [];
  function partition(v, used) {
    if (v === 9) { partitions.push(colours.slice()); return; }
    for (let c=0; c<Math.min(4,used+1); ++c) if (!(rows[v] & colours[c])) {
      colours[c] |= bit(v);
      partition(v+1, Math.max(used,c+1));
      colours[c] ^= bit(v);
    }
  }
  partition(0,0);
  if (!partitions.length || partitions.some(p => p.includes(0)))
    throw Error("Invalid four-chromatic base: "+word);
  const deg = rows.map(pop);
  const must = rows.reduce((m,r,i)=>m|(r===0?bit(i):0),0);
  const choices = [];
  for (let mask=0; mask<512; ++mask) {
    const cost = pop(mask);
    if (cost<4 || cost>18-edges || (mask&must)!==must) continue;
    let allowed = true;
    for (let i=0; i<9; ++i) if (mask&bit(i))
      for (let j=0; j<9; ++j) if ((mask&rows[i]&bit(j)) && (mask&rows[i]&rows[j]))
        allowed = false;
    if (allowed) choices.push({mask,cost,
      blocks:Uint8Array.from(partitions, p=>p.every(c=>(c&mask)!==0))});
  }
  const byColour = partitions.map((_,k)=>choices.flatMap((x,j)=>x.blocks[k]?[j]:[]));
  const affordable = [];
  for (let w=4; w<=18-edges; ++w)
    affordable[w] = byColour.map(inds=>inds.filter(j=>choices[j].cost<=w));
  let nodes = 0, covers = 0;
  function visit(open, selected, budget) {
    ++nodes;
    const d = selected.length;
    for (let i=0; i<9; ++i) {
      let possible = deg[i]+4-d;
      for (const j of selected) if (choices[j].mask&bit(i)) ++possible;
      if (possible<4) return;
    }
    if (!open.length) { ++covers; return; }
    if (d===4 || budget<4*(4-d)) return;
    const cap = Math.min(18-edges,budget-4*(3-d));
    let pivot = null;
    for (const k of open) {
      const available = affordable[cap][k];
      if (!pivot || available.length < pivot.length) pivot = available;
      if (!pivot.length) return;
    }
    for (const j of pivot)
      visit(open.filter(k=>!choices[j].blocks[k]),[...selected,j],budget-choices[j].cost);
  }
  visit([...partitions.keys()],[],30-edges);
  return {word,edges,colour_partitions:partitions.length,allowed_neighbourhoods:choices.length,nodes,covers};
}

function assess(words) {
  if (words.length!==14664 || words.some((w,i)=>!Number.isSafeInteger(w) || w<0 ||
      w>=2**36 || (i && words[i-1]>=w))) throw Error("Invalid sorted nine-core table");
  function edgeCount(n) { let k=0; while(n){ k+=n%2; n=Math.floor(n/2); } return k; }
  const records = words.filter(w=>edgeCount(w)<=14).map(blockerSearch);
  const sizes = Object.fromEntries([10,11,12,13,14].map(k =>
    [k,records.filter(row=>row.edges===k).length]));
  return {schema_version:1,source_table_sha256:"a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9",
    vertices:13,maximum_edges:30,minimum_degree:4,independent_vertices:4,
    nine_core_table_count:words.length,base_count:records.length,base_counts:sizes,
    nodes:records.reduce((n,r)=>n+r.nodes,0),covers:records.reduce((n,r)=>n+r.covers,0),records};
}

const bytes = fs.readFileSync(process.argv[2]);
const digest = crypto.createHash("sha256").update(bytes).digest("hex");
if (digest !== "a094c28ddb94931121ca6c6d98e81a22c6e84c12eb29817b1b447dbdc4cba3a9")
  throw Error("Nine-core file differs from the frozen source");
const answer = assess(JSON.parse(bytes));
process.stdout.write(JSON.stringify(answer,null,2)+"\n");
if (answer.covers!==0) process.exitCode=1;
