#!/usr/bin/env node
"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

function auditTenFactorPilot(dataSource, certificateSource) {
  const maskBody = dataSource.match(/private def profileMasks[^]*?:= #\[([^]*?)\n\]/)?.[1];
  const labelBody = dataSource.match(/private def profileLabels[^]*?:= #\[([^]*?)\n\]/)?.[1];
  if (!maskBody || !labelBody) throw Error("Missing concrete profile arrays");
  const masks = [...maskBody.matchAll(/\{([^}]*)\}/g)].map(match => match[1].split(",").map(value => Number(value.trim())));
  const labels = labelBody.split(",").map(value => value.trim()).filter(Boolean).map(Number);
  if (labels.some(label => !Number.isSafeInteger(label))) throw Error("A label exceeds the exact numeric domain");
  if (masks.length !== 5148 || labels.length !== 5148) throw Error("Concrete profile count changed");
  for (const mask of masks) {
    if (mask.some(point => !Number.isInteger(point) || point < 0 || point >= 255)) throw Error("Unbounded profile");
    if (new Set(mask).size !== mask.length) throw Error("Repeated position in concrete profile");
  }
  const bits = new Map();
  for (const match of dataSource.matchAll(/^def ((?:labelBits|maskBits|singleBits)\d+) : Nat := (0x[0-9a-f]+)$/gm)) bits.set(match[1], BigInt(match[2]));
  let verifiedLabels = 0, verifiedMasks = 0, verifiedSingles = 0;
  for (const [name, value] of bits) {
    if (name.startsWith("labelBits")) {
      const label = Number(name.slice(9));
      let expected = 0n;
      for (let choice=0; choice<labels.length; choice++) if(labels[choice] === label) expected |= 1n << BigInt(choice);
      if(value !== expected) throw Error("Incorrect label deletion mask " + name);
      verifiedLabels++;
    } else if(name.startsWith("maskBits")) {
      const choice = Number(name.slice(8));
      const expected = masks[choice].reduce((mask, point) => mask | 1n << BigInt(point), 0n);
      if(value !== expected) throw Error("Incorrect profile mask " + name);
      verifiedMasks++;
    } else {
      const choice = Number(name.slice(10));
      if(value !== 1n << BigInt(choice)) throw Error("Incorrect single-profile mask " + name);
      verifiedSingles++;
    }
  }
  const universes = new Map(), allowed = new Map();
  for(const match of certificateSource.matchAll(/^def (universe|allowed)(\d+) : Nat := (0x[0-9a-f]+)$/gm)) {
    (match[1] === "universe" ? universes : allowed).set(Number(match[2]), BigInt(match[3]));
  }
  const popcount = value => { let count=0; while(value){value &= value-1n; count++;} return count; };
  const nodes = new Map(), leafDetails = [], branchDetails = [];
  let checkedCapacities = 0, maximumMargin = 0;
  for(const match of certificateSource.matchAll(/^theorem noCoverNode(\d+) :\n([^]*?)\n#print axioms noCoverNode\1/gm)) {
    const id=Number(match[1]), body=match[2];
    const header=body.match(/positions 255 universe(\d+)\)\s+(\d+)\s+\(positions 5148 allowed(\d+)\)/);
    if(!header || +header[1]!==id || +header[3]!==id) throw Error("Node header mismatch");
    const budget=Number(header[2]), universe=universes.get(id), choices=allowed.get(id);
    if(universe===undefined || choices===undefined || universe >> 255n || choices >> 5148n) throw Error("Missing or out-of-range node bitset");
    const current={universe,allowed:choices,budget};
    if(body.includes("apply checked_noCover")) {
      const leaf=body.match(/masks labels (\d+) \[([^\]]*)\]/);
      if(!leaf) throw Error("Capacity row not found");
      const threshold=Number(leaf[1]), weights=new Map();
      if(threshold<2) throw Error("Free-pair capacity was weakened");
      for(const item of leaf[2].matchAll(/\((-?\d+),\s*(\d+)\)/g)) {
        const label=Number(item[1]), weight=Number(item[2]);
        weights.set(label,(weights.get(label)??0)+weight);
      }
      const upperBound=threshold*budget+[...weights.values()].reduce((sum,weight)=>sum+weight,0);
      const count=popcount(universe);
      if(upperBound>=count) throw Error("Invalid strict capacity bound at node "+id);
      for(let choice=0;choice<5148;choice++) {
        if((choices & (1n << BigInt(choice))) === 0n) continue;
        let intersection=0;
        for(const point of masks[choice]) if(universe & (1n << BigInt(point))) intersection++;
        if(intersection>threshold+(weights.get(labels[choice])??0)) throw Error("Invalid profile capacity at node "+id+", choice "+choice);
        checkedCapacities++;
      }
      maximumMargin=Math.max(maximumMargin,count-upperBound);
      leafDetails.push({id,budget,points:count,upper_bound:upperBound,threshold,weights:[...weights]});
    } else {
      const branch=body.match(/apply checked_branch 255 5148 universe(\d+) allowed(\d+) (\d+) (\d+)\s+masks labels (maskBits\d+) (labelBits\d+) (singleBits\d+)/);
      const children=[...body.matchAll(/exact noCoverNode(\d+)/g)].map(row=>Number(row[1]));
      if(!branch || +branch[1]!==id || +branch[2]!==id || +branch[3]!==budget || children.length!==2) throw Error("Branch declaration mismatch");
      const choice=Number(branch[4]), included=nodes.get(children[0]), excluded=nodes.get(children[1]);
      if(!included || !excluded || children.some(child=>child>=id)) throw Error("Non-earlier branch premise");
      if(branch[5]!=="maskBits"+choice || branch[6]!=="labelBits"+labels[choice] || branch[7]!=="singleBits"+choice) throw Error("Branch label mismatch");
      if(included.universe!==(universe & ~bits.get(branch[5])) || included.allowed!==(choices & ~bits.get(branch[6])) || included.budget!==Math.max(0,budget-1)) throw Error("Invalid inclusion transition at node "+id);
      if(excluded.universe!==universe || excluded.allowed!==(choices & ~bits.get(branch[7])) || excluded.budget!==budget) throw Error("Invalid exclusion transition at node "+id);
      branchDetails.push({id,choice,label:labels[choice],included:children[0],excluded:children[1]});
    }
    nodes.set(id,current);
  }
  if(nodes.size!==64 || leafDetails.length+branchDetails.length!==64) throw Error("Pilot coverage incomplete");
  return {profiles:masks.length,positions:255,labels:new Set(labels).size,data_bitset_equalities:{label:verifiedLabels,mask:verifiedMasks,single:verifiedSingles},nodes:nodes.size,capacity_leaves:leafDetails.length,branches:branchDetails.length,checked_allowed_profile_capacities:checkedCapacities,largest_strict_capacity_margin:maximumMargin,leaves:leafDetails,transitions:branchDetails};
}

function auditFiniteCoverSmall() {
  const count=value=>{let n=0;while(value){value&=value-1;n++;}return n;};
  function coverable(universe,budget,allowed,masks,labels) {
    for(let selected=0;selected<4;selected++) {
      if((selected & ~allowed)!==0 || count(selected)>budget)continue;
      if(selected===3 && labels[0]===labels[1])continue;
      let covered=0;
      for(let choice=0;choice<2;choice++)if(selected & (1<<choice))covered|=masks[choice];
      if(count(universe & ~covered)<=2*(budget-count(selected)))return true;
    }
    return false;
  }
  let states=0,branchImplications=0,capacityBounds=0,zeroBudget=0;
  for(let first=0;first<64;first++)for(let second=0;second<64;second++) {
    const masks=[first,second];
    for(const labels of [[0,0],[0,1]])for(let allowed=0;allowed<4;allowed++)for(let budget=0;budget<=3;budget++) {
      states++;
      const parent=coverable(63,budget,allowed,masks,labels);
      if(budget===0){zeroBudget++;if(parent)throw Error("Zero budget covered a nonempty universe");}
      if(!parent)continue;
      for(let choice=0;choice<2;choice++) {
        let retained=0;
        for(let other=0;other<2;other++)if((allowed & (1<<other)) && labels[other]!==labels[choice])retained|=1<<other;
        const included=coverable(63 & ~masks[choice],Math.max(0,budget-1),retained,masks,labels);
        const excluded=coverable(63,budget,allowed & ~(1<<choice),masks,labels);
        if(!included&&!excluded)throw Error("Branch lost an admissible cover");
        branchImplications++;
      }
      for(let threshold=2;threshold<=4;threshold++) {
        const weights=new Map();
        for(let choice=0;choice<2;choice++)if(allowed & (1<<choice)) {
          const excess=Math.max(0,count(masks[choice])-threshold);
          weights.set(labels[choice],Math.max(weights.get(labels[choice])??0,excess));
        }
        const upper=threshold*budget+[...weights.values()].reduce((sum,value)=>sum+value,0);
        if(6>upper)throw Error("Capacity bound rejected an admissible cover");
        capacityBounds++;
      }
    }
  }
  if(coverable(63,2,3,[7,56],[0,0]))throw Error("Repeated labels bypassed uniqueness");
  if(!coverable(63,2,3,[7,56],[0,1]))throw Error("Distinct disjoint profiles were rejected");
  if(!coverable(63,3,0,[0,0],[0,0]))throw Error("Three free pairs failed to cover six points");
  return {universe_positions:6,profiles_per_case:2,all_mask_pairs:4096,label_patterns:2,budgets:[0,1,2,3],states,branch_implications:branchImplications,capacity_bounds:capacityBounds,zero_budget_states:zeroBudget,explicit_repeated_label_control:"passed",explicit_free_pair_control:"passed"};
}

const directory = process.argv[2] || __dirname;
const expectedHashes = {
  "FiniteCoverCertificates.lean": "9ebc3930c4c40609caa8f43e0ad03b4a67e199ac41f1f58fe6633bece485e27d",
  "FiniteCoverBitsets.lean": "6d687e09d078358cc48d4401d1e7b05ca3f3bec7de96b88972b1676ab7abc31b",
  "TenFactorData.lean": "0c8c006ea1b073f2801c11335ec673a35596f772c68b020551ae0cd578c55e2f",
  "TenFactorCertificate000.lean": "f2a016f96e2e6a9cc4f7d4d3258a4edbdd5278f66f3f9bf8575c62643be7ab64"
};
const sources = {};
for (const [name, expected] of Object.entries(expectedHashes)) {
  const bytes = fs.readFileSync(path.join(directory, name));
  const actual = crypto.createHash("sha256").update(bytes).digest("hex");
  if (actual !== expected) throw Error("Pinned source mismatch in " + name);
  sources[name] = bytes.toString("utf8");
}
const result = {
  source_hashes: expectedHashes,
  concrete_pilot: auditTenFactorPilot(sources["TenFactorData.lean"], sources["TenFactorCertificate000.lean"]),
  small_exhaustive_model: auditFiniteCoverSmall()
};
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
