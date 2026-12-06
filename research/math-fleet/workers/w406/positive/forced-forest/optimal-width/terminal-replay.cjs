#!/usr/bin/env node
"use strict";

// Replay W114's original degree-coded forest and test the derived terminal
// criterion against the direct product test at every actual successor.
const fs = require("node:fs");
const path = require("node:path");
const numerical = path.resolve(process.argv[2]);
const {DegreeReader} = require(path.join(numerical, "47-degree-replay.cjs"));
const {K} = require(path.join(numerical, "high_horizon.cjs"));
const packet = fs.readFileSync(path.join(numerical, "47-degree-v2.lean"), "utf8");
const meta = JSON.parse(fs.readFileSync(path.join(numerical, "47-degree-v2-cursors.json"), "utf8"));
const reader = new DegreeReader(packet, meta);
const root = {level:45, b:47, c:1, D:"268435456", X:[13,19,31,43,47]};
const exclusions = new Set([23n,137n,547n]);
const result = {states:0, priced:0, terminals:0, edges:0, prunable:0,
  zero_parent_edges_prunable:0, positive_parent_edges_prunable:0,
  rows_with_children:0, rows_only_terminal:0, rows_mixed:0,
  slots:0, skipped_slots:0, zero_parent_slots:0, zero_parent_skipped_slots:0,
  priced_cursor_changes_at_terminals:0, boundary_level:0};
function candidates(state, z, limit) {
  const products = [1n];
  for (const f of state.X) {
    const n = products.length;
    for (let i=0; i<n; ++i) {
      const v=products[i]*BigInt(f);
      if (2n*v<=z) products.push(v);
    }
  }
  let slots=0, skipped=0;
  const lower=BigInt(state.b);
  for (const product of products) {
    for (let j=0, base=product; j<=state.c; ++j, base*=3n) {
      for (let v=2n*base; v<=z; v*=2n) {
        const q=v-1n;
        if (q<=lower || exclusions.has(q)) continue;
        ++slots;
        if (q<=limit) ++skipped;
      }
    }
  }
  result.slots+=slots; result.skipped_slots+=skipped;
  if (state.c===0) {
    result.zero_parent_slots+=slots;
    result.zero_parent_skipped_slots+=skipped;
  }
}
const stack=[[root,null]];
while(stack.length) {
  const [state,prior]=stack.pop(), before=reader.position();
  const row=reader.step(state,prior);
  ++result.states;
  if(row.terminal) {
    ++result.terminals;
    if(String(before)!==String(reader.position())) ++result.priced_cursor_changes_at_terminals;
    continue;
  }
  ++result.priced;
  const B=2n*K(state), D=BigInt(state.D), limit=D/(B-D);
  candidates(state, BigInt(row.z), state.level>1 ? limit : 0n);
  if(row.children.length) ++result.rows_with_children;
  let stopped=0;
  for(const child of row.children) {
    ++result.edges;
    const terminal=2n*K(child)<=BigInt(child.D);
    const predicted=BigInt(child.b)<=limit;
    if(terminal!==predicted) throw Error("terminal test disagrees at "+JSON.stringify(child));
    if(terminal && state.level<=1) ++result.boundary_level;
    if(terminal && state.level>1) {
      ++result.prunable; ++stopped;
      if(state.c===0) ++result.zero_parent_edges_prunable;
      else ++result.positive_parent_edges_prunable;
    }
  }
  if(stopped) {
    if(stopped===row.children.length) ++result.rows_only_terminal;
    else ++result.rows_mixed;
  }
  for(let i=row.children.length-1;i>=0;--i) stack.push([row.children[i],row.z]);
}
if(result.states!==369516 || result.prunable===0 || result.edges+1!==result.states ||
   result.terminals!==result.prunable || result.priced_cursor_changes_at_terminals!==0 ||
   reader.index!==278368 || reader.bit!==meta.cut_bits || reader.byte!==meta.sparse_bytes || reader.next!==-1)
  throw Error("incomplete terminal/reader inventory");
console.log(JSON.stringify({...result,cursor:reader.position()},null,2));
