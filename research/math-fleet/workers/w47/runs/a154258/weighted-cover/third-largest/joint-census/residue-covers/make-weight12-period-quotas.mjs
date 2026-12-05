#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {smallPrimes, maximalConductors, directCases, allParts, trial} from "./make-weight11-period-quotas.mjs";

const directory = path.dirname(fileURLToPath(import.meta.url));
const read = name => JSON.parse(fs.readFileSync(path.join(directory,name),"utf8"));
const hints = read("trial-hints.json");
const previous = read("weight11-period-quotas.json");
const previousIndex = new Map(previous.groups.map(row => [row.period,row]));
const base = directCases(12,hints).cases;
const current = allParts(base);
const earlier = allParts(directCases(11,hints).cases);
const periods = Object.keys(current.pieces).map(Number).sort((a,b)=>a-b);
const fresh = periods.filter(t => !previousIndex.has(t));
for (const t of periods) {
  if (previousIndex.has(t) && current.pieces[t] !== earlier.pieces[t]) {
    throw Error("An inherited primitive factor group differs at true period "+t);
  }
}

function initialCensus() {
  const maximal = maximalConductors(12);
  const cap = 2*3**11;
  const eligible = new Set();
  for (const m of maximal) {
    for(let d=1;d*d<=m;d++) if(m%d===0) {eligible.add(d);eligible.add(m/d);}
  }
  return {weight:12,maximal_conductors:maximal,eligible:eligible.size,maximum:cap,
    raw_true_period_ceiling:6*cap,primitive_groups:periods.length,
    inherited:periods.length-fresh.length,new_periods:fresh,
    raw_joint_bits:BigInt(current.joint).toString(2).length,
    peak_raw_quota:Math.max(...Object.values(base).map(r=>r.quota)),
    peak_conductor_primes:Math.max(...Object.values(base).map(r=>r.ps.length))};
}

const mode = process.argv[2] ?? "initial";
if (mode==="initial") {
  console.log(JSON.stringify(initialCensus()));
} else if (mode==="range") {
  const first=Number(process.argv[3]), end=Number(process.argv[4]);
  if (!Number.isInteger(first) || !Number.isInteger(end) || first<0 || first>=end || end>fresh.length)
    throw Error("Expected a half-open index range within the fresh period list");
  const primes=smallPrimes(1000000);
  const rows=fresh.slice(first,end).map(t=>trial(t,BigInt(current.pieces[t]),primes));
  console.log(JSON.stringify({first,end,rows}));
} else if (mode==="assemble") {
  const output=new Map(previous.groups.map(r=>[r.period,r]));
  let additionalTrials=0;
  for (const file of process.argv.slice(3)) {
    const data=JSON.parse(fs.readFileSync(file,"utf8"));
    if (data.rows.length!==data.end-data.first || data.first<0 || data.end>fresh.length)
      throw Error("Invalid input range: "+file);
    for (const [i,record] of data.rows.entries()) {
      if (record.period!==fresh[data.first+i] || output.has(record.period)) throw Error("Invalid or repeated period");
      const {checked,...row}=record;
      if(!Number.isSafeInteger(checked)||checked<0)throw Error("Invalid trial count");
      additionalTrials+=checked;output.set(row.period,row);
    }
  }
  const groups=periods.map(t=>{if(!output.has(t))throw Error("Missing period "+t);return output.get(t)});
  const indices=new Map(periods.map((t,i)=>[t,i]));
  const cases={};
  for(const [m,ds] of Object.entries(current.members)) {
    const ids=ds.map(t=>indices.get(t)),quota=ids.reduce((n,i)=>n+groups[i].quota,0);
    if(quota>base[m].quota)throw Error("Refinement increased the unclassified-prime bound");
    cases[m]={quota,original_quota:base[m].quota,groups:ids};
  }
  console.log(JSON.stringify({weight:12,distinct_groups:groups.length,trial_limit:1000000,
    candidate_period_multiple:500000,tested_candidate_primes:previous.tested_candidate_primes+additionalTrials,groups,cases}));
} else {
  throw Error("Expected initial, range, or assemble");
}
