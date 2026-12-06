import fs from "node:fs";
import { restrictedGeometricClosure } from "../n51-diagonal/free-aspect/siss/restricted_geometric_closure.mjs";

const origin = new URL("../n51-diagonal/free-aspect/", import.meta.url);
const roots = fs.readFileSync(new URL("siss/siss21-22-geometric-roots.txt",origin),"utf8").trim().split(/\s+/);
const rules = JSON.parse(fs.readFileSync(new URL("physical-macros/verified-archive-recipes.json",origin),"utf8")).rules;
const anchor = 0x3000000000003c00cf0cccff3n;
const allowed = ((1n<<98n)-1n)^anchor;
const barrier = [2,9,10,11,12,15,20,30,31,36];
const mask = barrier.reduce((a,k)=>a|(1n<<BigInt(k-1)),0n);
if (mask&allowed) throw Error("A barrier label is available outside the anchor");

const rootsAsBits = roots.map(s=>BigInt("0x"+s));
if (rootsAsBits.some(m=>!(m&mask))) throw Error("A source escaped the ten-label barrier");
const relevant = rules.filter(([k])=>barrier.includes(k));
if (relevant.some(([,s])=>!(BigInt("0x"+s)&mask))) throw Error("A geometric substitution escapes the barrier");
const full = restrictedGeometricClosure([],roots,rules,allowed);
if (full.positive.length || full.survivingRoots) throw Error("Unexpected compatible donor");

// Independent scarce-label set-cover search. Every disjoint group of
// uncovered source masks costs at least one new label. Branching on one
// uncovered source considers every possible hitting set.
function bits(m) {
  const out=[];
  for(let i=0;m;i++,m>>=1n)if(m&1n)out.push(i);
  return out;
}
const forbidden=bits(rootsAsBits.reduce((s,b)=>s|b,0n)&~allowed);
if (forbidden.length>32) throw Error("Expected at most 32 relevant labels");
const positions = forbidden.map((i)=>1n<<BigInt(i));
const indexMask = m=>positions.reduce((s,b,i)=>(m&b)?((s | 1<<i)>>>0):s,0);
const families = [...new Set(rootsAsBits.map(indexMask))].sort((a,b)=>bits(BigInt(a)).length-bits(BigInt(b)).length);
const minimal=[];
for(const row of families) if(!minimal.some(sm=>(sm&row)>>>0===sm)) minimal.push(row);
let calls=0, prunes=0, best=barrier.length;
function search(remaining,used) {
  calls++;
  if (!remaining.length) { best=Math.min(best,used); return; }
  let usedBits=0, lower=0;
  for(const m of remaining) if(!(m&usedBits)) {usedBits|=m; lower++;}
  if(used+lower>=best){prunes++;return;}
  const branches=bits(BigInt(remaining[0])).map(i=>remaining.filter(m=>!(m&(1<<i)))).sort((a,b)=>a.length-b.length);
  for(const part of branches) search(part,used+1);
}
search(minimal,0);
if(best!==barrier.length) throw Error("The recorded hitting-set lower bound changed");
console.log(JSON.stringify({anchor:anchor.toString(16),allowed:allowed.toString(16),
  source_count:roots.length,rule_count:rules.length,barrier,barrier_mask:mask.toString(16),
  touching_rule_count:relevant.length,minimum_hitting_cardinality:best,
  irredundant_conflict_patterns:minimal.length,search_nodes:calls,lower_bound_prunes:prunes,
  family_closure:full},null,2));
