"use strict";
// Use a covering LP only to suggest integer prices. The unchanged exact
// predicates check every returned vector, and Lean reconstructs every edge.
const fs=require("node:fs");
const path=require("node:path");
const {loadEvidence}=require("./replay_frontier.cjs");
const {proof}=require("./render_small.cjs");
const {priceAt}=require("./retune_roots.cjs");
function coverPrices(state, _cutoff, normalizedHorizon, buckets, unit) {
  const factorCount = state.X.length;
  const constraintCount = buckets.length;
  const floor = 2 / (normalizedHorizon - 1);
  if (factorCount === 0) return [0];

  // The dual packs the charge constraints into factor capacities of one.
  // The reduced costs on the slack columns give a covering price for each factor.
  const last = constraintCount + factorCount;
  const tableau = Array.from({length: factorCount + 1}, () => new Float64Array(last + 1));
  const objective = tableau[factorCount];
  for (let i = 0; i < factorCount; i++) {
    tableau[i][constraintCount + i] = 1;
    tableau[i][last] = 1;
  }
  for (let j = 0; j < buckets.length; j++) {
    const bucket = buckets[j];
    const charge = 2 / (bucket.q - 1) - floor * bucket.indices.length;
    objective[j] = -Math.max(0, charge);
    for (const index of bucket.indices) tableau[index][j] = 1;
  }

  let iterations = 0;
  while (iterations++ < 4000) {
    const entering = objective.subarray(0, last).findIndex(cost => cost < -1e-12);
    if (entering < 0) break;
    let leaving = -1;
    let ratio = Infinity;
    for (let i = 0; i < factorCount; i++) {
      const coefficient = tableau[i][entering];
      if (coefficient > 1e-11 && tableau[i][last] / coefficient < ratio - 1e-11) {
        leaving = i;
        ratio = tableau[i][last] / coefficient;
      }
    }
    if (leaving < 0) return null;
    const pivot = tableau[leaving][entering];
    for (let j = 0; j <= last; j++) tableau[leaving][j] /= pivot;
    for (let i = 0; i <= factorCount; i++) {
      const multiple = tableau[i][entering];
      if (i === leaving || Math.abs(multiple) <= 1e-15) continue;
      for (let j = 0; j <= last; j++) tableau[i][j] -= multiple * tableau[leaving][j];
    }
  }
  if (iterations >= 4000) return null;
  const prices = Array.from({length: factorCount}, (_, i) =>
    Math.ceil(Math.max(0, floor + objective[constraintCount + i]) * unit));
  return [0, ...prices];
}

function makeAdaptiveChecker(arithmetic, priceAt, proposePrices) {
  const memo = new Map();
  const ceilDiv = (a, b) => (a + b - 1n) / b;
  const maximum = (...values) => values.reduce((a, b) => a > b ? a : b);

  function choices(state) {
    const lower = BigInt(state.b);
    const scale = BigInt(state.D);
    const factors = state.X.map(BigInt);
    const threshold = 6n * factors.reduce((a, b) => a * b, 1n);
    if (threshold <= scale) return {terminal: true};
    const horizon = maximum(1024n, 4n * (lower + 1n),
      ceilDiv(128n * BigInt(factors.length + 1) * threshold, threshold - scale));
    const candidates = arithmetic.successor(lower, scale, factors, horizon + 1n);
    const byPrime = new Map(candidates.map(([prime, , X]) => [String(prime), {b:prime, X}]));
    const cutoffs = [...byPrime.keys()].map(BigInt).sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
    if (cutoffs.at(-1) !== horizon) cutoffs.push(horizon);
    const baseline = {H:horizon, z:horizon, children:[...byPrime.values()]};
    for (const cutoff of cutoffs) {
      const price = priceAt(state, baseline, cutoff, arithmetic, proposePrices,
        [1n, 4n, 16n, 256n, 4096n]);
      if (!price) continue;
      const children = arithmetic.successor(lower, scale, factors, cutoff).map(([b, D, X]) =>
        ({level:state.level - 1, b:String(b), D:String(D), X:X.map(String)}));
      return {p:price, children};
    }
    return null;
  }

  function prove(root, budget) {
    let count = 0;
    let terminal = 0;
    const rows = [];
    function visit(state) {
      if (count >= budget || state.level <= 0) return false;
      count++;
      const key = [state.level, state.b, state.D, ...state.X].join("/");
      if (!memo.has(key)) memo.set(key, choices(state));
      const solution = memo.get(key);
      if (!solution) return false;
      if (solution.terminal) {
        terminal++;
        rows.push({s:state, terminal:true});
        return true;
      }
      if (!solution.children.every(visit)) return false;
      rows.push({s:state, p:solution.p, children:solution.children});
      return true;
    }
    const ok = visit(root);
    return {ok, count, term:terminal, rows:ok ? rows : []};
  }
  return {prove, choices};
}

function render(repository,output,profile){
 const {rows,checker}=loadEvidence(repository);
 const engine=makeAdaptiveChecker(checker,priceAt,coverPrices);
 const wanted=JSON.parse(fs.readFileSync(profile,"utf8"));
 const dir=path.join(output,"MathFleet/W406/Forest47"),NS="MathFleet.W406.Forest47";
 fs.mkdirSync(dir,{recursive:true});
 const term=(state)=>"ZeroThree.Valid "+[state.level,state.b,state.D,"["+state.X.join(",")+"]"].join(" ");
 const key=s=>[s.level,s.b,s.D,...s.X].join("/");
 const name=(i)=>String(i).padStart(4,"0");
 const result=[],fields=[],proofs=[],imports=[];
 const module=(n,txt)=>fs.writeFileSync(path.join(dir,n+".lean"),txt.join("\n")+"\n");
 for(const item of wanted){
   const {i,old,new:expected}=item,root=rows[i];
   if(old!==root.rows||old<=32)throw Error("unexpected original root "+i);
   const tree=engine.prove(root.state,150);
   if(!tree.ok||tree.count!==expected)throw Error("independent search disagrees at root "+i);
   const ids=new Map(),lookup=new Map();
   tree.rows.forEach(({s},j)=>{
     const id=j===tree.rows.length-1?0:j+1,k=key(s);
     if(ids.has(k))throw Error("duplicate subtree state");
     ids.set(k,id);lookup.set(id,{state:s,xs:s.X});
   });
   let chunk=[],prior="Cuts",part=0;
   function flush(){
     if(!chunk.length)return;
     const mod="Adaptive"+name(i)+"Part"+String(part++).padStart(3,"0");
     module(mod,["import "+NS+"."+prior,"namespace "+NS,"open MathFleet.W114",
       "set_option maxRecDepth 131072","set_option maxHeartbeats 100000000",...chunk,"end "+NS]);prior=mod;chunk=[];
   }
   for(const row of tree.rows){
     const s=row.s,children=(row.children??[]).map(t=>ids.get(key(t)));
     if(children.includes(undefined))throw Error("unproved successor");
     chunk.push(proof(i,{state:s,xs:s.X,witness:row.p,local:ids.get(key(s)),children,lookup}));
     if(chunk.length===16)flush();
   }
   flush();imports.push("import "+NS+"."+prior);
   fields.push("  z"+name(i)+" : "+term(root.state));
   proofs.push("  z"+name(i)+" := small"+name(i)+"_0");
   result.push({root:i,original_rows:old,checked_states:tree.count,terminal:tree.term,parts:part});
 }
 module("AdaptiveFrontier",[...imports,"namespace "+NS,"open MathFleet.W114",
   "structure AdaptiveCuts : Prop where",...fields,
   "theorem provedAdaptiveCuts : AdaptiveCuts where",...proofs,"#print axioms provedAdaptiveCuts","end "+NS]);
 return result;
}
module.exports = {makeAdaptiveChecker, coverPrices};
if(require.main===module){if(process.argv.length!==5)throw Error("usage: node render_adaptive.cjs REPO OUT PROFILE");
 console.log(JSON.stringify(render(...process.argv.slice(2)),null,2));}
