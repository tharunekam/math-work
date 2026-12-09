"use strict";

const {makePrimeFamilyIndex,primesThrough} = require("../enumerate-witnesses.cjs");

function requireCondition(condition, message) {
  if (!condition) throw new Error(message);
}

function sameNumbers(left, right) {
  const sortedLeft=[...left].sort((a,b)=>a-b);
  const sortedRight=[...right].sort((a,b)=>a-b);
  return sortedLeft.length===sortedRight.length &&
    sortedLeft.every((value,index)=>value===sortedRight[index]);
}

function auditNeighborhood(plan, rows) {
  const primes=primesThrough(12000);
  const base=primes.slice(0,plan.base_prime_count);
  const original=new Set(plan.original_support);
  const families=makePrimeFamilyIndex(base,plan.base_selected_count,[2]);
  const requested=[...plan.family_indices].sort((a,b)=>a-b);
  requireCondition(new Set(requested).size===requested.length,"duplicate requested family");
  const removedChoices=plan.original_support.length-1;
  const addedChoices=base.length-plan.original_support.length;
  const changes=plan.allowed_changes ?? [{removed:2,added:2}];
  const choose=(n,k)=>{
    let value=1;
    for (let j=1;j<=k;j++) value=value*(n-j+1)/j;
    return value;
  };
  requireCondition(changes.every(change=>Number.isSafeInteger(change.removed) &&
    Number.isSafeInteger(change.added) && change.removed>=0 && change.removed<=removedChoices &&
    change.added>=0 && change.added<=addedChoices &&
    plan.original_support.length-change.removed+change.added===plan.base_selected_count),
    "invalid neighborhood cardinality");
  requireCondition(new Set(changes.map(change=>change.removed+","+change.added)).size===changes.length,
    "duplicate neighborhood pattern");
  const expectedCount=changes.reduce((total,change)=>total+
    choose(removedChoices,change.removed)*choose(addedChoices,change.added),0);
  requireCondition(requested.length===expectedCount,"incomplete neighborhood family count");
  requireCondition(original.has(2) && original.size===plan.original_support.length,
    "invalid original prime support");
  requireCondition(plan.original_support.every(prime=>base.includes(prime)),
    "original support is outside the prescribed prime prefix");
  const products=new Map();
  for (const index of requested) {
    requireCondition(Number.isSafeInteger(index) && index>=0 && index<families.total,
      "family index outside its exact catalog");
    const family=families.at(index);
    requireCondition(family.includes(2) && family.length===plan.base_selected_count,
      "family does not preserve the prescribed size and prime two");
    const added=family.filter(prime=>!original.has(prime)).length;
    const removed=plan.original_support.filter(prime=>!family.includes(prime)).length;
    requireCondition(changes.some(change=>change.added===added && change.removed===removed),
      "requested family is outside the exact prescribed neighborhood");
    products.set(index,family.reduce((product,prime)=>product*BigInt(prime),1n));
  }
  const minimum=[...products.values()].reduce((left,right)=>left<right?left:right);
  requireCondition(String(minimum)===plan.minimum_prefix_product,"minimum prefix product differs");
  const upper=BigInt(plan.upper),cap=(upper-1n)*upper;
  requireCondition(String(cap)===plan.exclusive_pronic_cap,"pronic search cap differs");
  const extraStart=plan.base_prime_count;
  const closedPosition=plan.closed_through_prime===undefined
    ? extraStart-1 : primes.indexOf(plan.closed_through_prime);
  requireCondition(closedPosition>=extraStart-1,"invalid closed prime interval");
  const excluded=plan.first_excluded_extra_prime.prime;
  const excludedPosition=primes.indexOf(excluded);
  requireCondition(excludedPosition>=extraStart,"invalid first excluded extra prime");
  const expectedExtras=primes.slice(extraStart,excludedPosition);
  requireCondition(sameNumbers(plan.extra_primes,expectedExtras),"extra-prime interval has gaps");
  const omittedCount=plan.record_index-plan.base_selected_count;
  const excludedProduct=primes.slice(excludedPosition,excludedPosition+omittedCount)
    .reduce((product,prime)=>product*BigInt(prime),1n);
  requireCondition(minimum*excludedProduct>cap,"tail cutoff does not follow from its product bound");
  requireCondition(rows.length===expectedExtras.length,"missing or duplicate extra-prime rows");
  const observed=new Set();
  const totals={requested:0,tested:0,pruned:0,candidates:0,factored:0,viable:0,unresolved:0,wall_seconds:0};
  const summary=[];
  for (const item of rows) {
    const index=item.extra_index,row=item.row;
    requireCondition(Number.isSafeInteger(index) && index>=0 && index<expectedExtras.length &&
      !observed.has(index),"invalid or duplicate extra-prime index");
    observed.add(index);
    const prime=expectedExtras[index],position=Math.max(primes.indexOf(prime),closedPosition);
    requireCondition(row.closed_through_prime===plan.closed_through_prime,
      "row closed prime interval differs");
    requireCondition(row.initialCount===position+1 && row.fixedCount===plan.base_selected_count+1 &&
      row.totalFamilies===families.total && row.catalog_total===families.total,
      "row family catalog differs");
    requireCondition(sameNumbers(row.requiredPrimes,[2,prime]) &&
      sameNumbers(row.excludedPrimes,primes.slice(extraStart,position+1).filter(value=>value!==prime)),
      "row required or excluded prime set differs");
    requireCondition(row.level===plan.record_index &&
      row.base_prime_count===plan.base_prime_count &&
      row.base_selected_count===plan.base_selected_count,"row parameters differ from the plan");
    requireCondition(row.source_commit===plan.source_commit,"row algorithm source differs");
    requireCondition(row.before===plan.upper && row.after===plan.upper &&
      row.exclusive_pronic_cap===plan.exclusive_pronic_cap,"row search bound differs");
    requireCondition(row.prescribed_extra_primes.length===1 &&
      row.prescribed_extra_primes[0]===prime,"row extra-prime identity differs");
    requireCondition(row.requested_families===requested.length &&
      sameNumbers(row.explicit_family_indices,requested),"row requested-family set differs");
    requireCondition(sameNumbers([...row.familyIndices,...row.product_pruned_indices],requested),
      "tested/pruned family partition differs");
    requireCondition(row.ranges===row.familyIndices.length,"tested-family count differs");
    const completion=primes.slice(position+1,position+omittedCount)
      .reduce((product,value)=>product*BigInt(value),1n);
    requireCondition(String(completion)===row.necessary_completion_product,
      "necessary completion product differs");
    const checked=new Set(row.familyIndices);
    for (const family of requested) {
      const feasible=products.get(family)*BigInt(prime)*completion<=cap;
      requireCondition(checked.has(family)===feasible,"incorrect necessary-product pruning");
    }
    requireCondition(row.viable===0 && row.unresolved.length===0 &&
      row.verified_witness===null && row.native_lean_verdict===null,
      "row contains an unresolved candidate, witness, or differing native status");
    for (const field of ["candidates","factored"]) {
      requireCondition(Number.isSafeInteger(row[field]) && row[field]>=0,"invalid row counter");
    }
    requireCondition(row.factored<=row.candidates,"factored candidates exceed candidates");
    requireCondition(Number.isFinite(row.wall_seconds) && row.wall_seconds>=0,"invalid elapsed time");
    const counts={extra_index:index,prime,requested:requested.length,tested:row.familyIndices.length,
      pruned:row.product_pruned_indices.length,candidates:row.candidates,factored:row.factored};
    for (const field of ["requested","tested","pruned","candidates","factored"]) totals[field]+=counts[field];
    totals.wall_seconds+=row.wall_seconds;
    summary.push(counts);
  }
  requireCondition(totals.requested===plan.requested_family_cases,"aggregate requested count differs");
  return {
    status:"COMPLETE_ORDINARY_POSITIVE_NEIGHBORHOOD_SEARCH",
    source:plan.source_commit,record_index:plan.record_index,upper:plan.upper,
    prime_family_count:requested.length,extra_prime_count:expectedExtras.length,
    first_excluded_extra_prime:plan.first_excluded_extra_prime,
    scope:plan.scope,all_requested_family_partitions_verified:true,
    all_necessary_product_pruning_verified:true,
    totals,rows:summary.sort((a,b)=>a.extra_index-b.extra_index),native_lean_verdict:null
  };
}

if (require.main===module) {
  const fs=require("node:fs"),cp=require("node:child_process"),crypto=require("node:crypto");
  const [repository,snapshot,planPath,rawPrefix,outputPath]=process.argv.slice(2);
  if (!repository || !/^[0-9a-f]{40}$/.test(snapshot||"") || !planPath || !rawPrefix || !outputPath)
    throw new Error("usage: node audit-two-swap-neighborhood.cjs REPOSITORY SNAPSHOT PLAN_PATH RAW_PREFIX OUTPUT");
  const git=args=>cp.execFileSync("git",["-C",repository,...args],{maxBuffer:64*1024*1024});
  const plan=JSON.parse(git(["show",snapshot+":"+planPath]).toString("utf8"));
  const directory=planPath.slice(0,planPath.lastIndexOf("/")+1);
  const listing=git(["ls-tree","-rz","--full-tree",snapshot,"--",directory]).toString("utf8");
  const entries=listing.split("\0").filter(Boolean).map(line=>{
    const match=/^[0-9]+ blob ([0-9a-f]{40})\t([\s\S]+)$/.exec(line);
    return match?{sha:match[1],path:match[2]}:null;
  }).filter(entry=>entry && entry.path.startsWith(directory+rawPrefix+"-") &&
    /-\d{3}-\d{3}\.json$/.test(entry.path));
  const rows=[],manifest=[];
  for (const entry of entries) {
    const raw=git(["cat-file","blob",entry.sha]);
    const actual=crypto.createHash("sha1").update(Buffer.from("blob "+raw.length+"\0")).update(raw).digest("hex");
    requireCondition(actual===entry.sha,"raw Git object digest differs");
    const contents=JSON.parse(raw.toString("utf8"));
    requireCondition(Array.isArray(contents),"raw file must be a row array");
    rows.push(...contents);
    manifest.push({path:entry.path,bytes:raw.length,git_blob_sha1:entry.sha,rows:contents.length});
  }
  const result={...auditNeighborhood(plan,rows),raw_snapshot:snapshot,raw_file_count:manifest.length,
    all_raw_bytes_and_hashes_matched:true,manifest};
  fs.writeFileSync(outputPath,JSON.stringify(result,null,2)+"\n");
}
module.exports={auditNeighborhood};
