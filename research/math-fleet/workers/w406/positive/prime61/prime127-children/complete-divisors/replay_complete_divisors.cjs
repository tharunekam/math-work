#!/usr/bin/env node
"use strict";
// Replay the original W114 degree packet and integer checks for the W406 prime-383 child.
// Every imported input is SHA256-bound before evaluation. Proposal search is disabled.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
if (process.argv.length !== 4) throw Error("Usage: node replay_complete_divisors.cjs <repository> <result.json>");
const repository = path.resolve(process.argv[2]);
const values = new Map();
const load = key => { if(!values.has(key)) throw Error("Missing replay input "+key); return values.get(key); };
const store = (key,value) => values.set(key,value);
const inputs = [
  {
    "key": "cloud-profile-high_horizon.cjs",
    "path": "research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/numerical/high_horizon.cjs",
    "commit": "1d360c4767a9625347b7c6fe2bb89788db0c374a",
    "sha256": "ba4276118f529000e399ced3e9ac255a0a39ce75efa765319524ad05e400e3c9"
  },
  {
    "key": "cloud-profile-high47.cjs",
    "path": "research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/numerical/high47.cjs",
    "commit": "1d360c4767a9625347b7c6fe2bb89788db0c374a",
    "sha256": "42b80695b7cea71a9ee3cf522b8afc39c8e0b63b8c7be9bf9a4f6c08844541de"
  },
  {
    "key": "cloud-profile-47-degree-replay.cjs",
    "path": "research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/numerical/47-degree-replay.cjs",
    "commit": "1d360c4767a9625347b7c6fe2bb89788db0c374a",
    "sha256": "1dc06a71a686b4da3dedd57f8e8f75af1f24000f2cef66377b02678a4f9e1df2"
  },
  {
    "key": "cloud-profile-verify_847.cjs",
    "path": "research/math-fleet/workers/w406/zero/direct/verify_847.cjs",
    "commit": "1d360c4767a9625347b7c6fe2bb89788db0c374a",
    "sha256": "3317351319b5f91b925e2b8584ba959d6bc7c81d0a794984ce875261ba11f6d9"
  },
  {
    "key": "cloud383-source",
    "path": "research/math-fleet/workers/w406/positive/prime61/prime127-children/cached383/Prime383Cached.lean",
    "commit": "1d360c4767a9625347b7c6fe2bb89788db0c374a",
    "sha256": "fd1955cb4df42212a9710ac68a97f2c9fc514b898bbe40e36728419dacb2d684"
  },
  {
    "key": "lookup-replay",
    "path": "research/math-fleet/workers/w406/positive/prime61/prime127-children/cached383/lookup-replay.json",
    "commit": "1d360c4767a9625347b7c6fe2bb89788db0c374a",
    "sha256": "5e302b7e86189a5a1acc74110c97587457bf9734e0cd133bfc5e4c82739d7b55"
  },
  {
    "key": "cloud383-gcd-source",
    "path": "research/math-fleet/workers/w406/positive/prime61/prime127-children/gcd383/Prime383Gcd.lean",
    "sha256": "7d2dfd86a6ca310c5ba045cfe860bc8236143ab891406a0191f1722af9e60980"
  },
  {
    "key": "divisor-source",
    "path": "research/math-fleet/workers/w406/positive/prime61/prime127-children/complete-divisors/Prime383Divisors.lean",
    "sha256": "736e8b24ce75cfde83409139946f5b80a331a78e1e357aced88f43d3acbd72f1"
  }
];
for (const input of inputs) {
  const bytes = fs.readFileSync(path.join(repository,input.path));
  if (crypto.createHash("sha256").update(bytes).digest("hex") !== input.sha256)
    throw Error("Source digest mismatch "+input.path);
  store(input.key,bytes.toString("utf8"));
}
store("prime383-cached-files", [["lookup-replay.json",load("lookup-replay")]]);
store("complete-factor-classifier", "  function comp(q) {\n    if(memo.has(q)) {\n      const prior=memo.get(q);\n      observe(q,prior.phase,prior.answer);\n      return prior.answer;\n    }\n    ++metrics.unique_composite_queries;\n    let phase=\"small\", answer=q>13n&&[3n,5n,7n,11n,13n].some(p=>q%p===0n);\n    if(!answer) {\n      const g=gcd(q,PRIM*bins[Number(q%251n)]);\n      phase=\"gcd\"; answer=g>1n&&g<q;\n      if(!answer) {\n        const word=late[Number((q+q/65536n)%484n)];\n        const d=word/4096n===q?word%4096n:0n;\n        answer=1n<d&&d<q&&q%d===0n;\n        phase=answer?\"explicit_divisor\":\"retained\";\n      }\n    }\n    if(memo.size>=49152)memo.clear();\n    memo.set(q,{phase,answer});observe(q,phase,answer);return answer;\n  }\n");
store("complete-factor-build", "\nfunction buildProfile(source, checkpoint) {\n  const modules = new Map();\n  const forbidden = { proposePrices(){throw Error(\"A proposal search was invoked during replay\");} };\n  const external = name => {\n    if (name === \"./linear_prices.cjs\") return forbidden;\n    if (name === \"node:fs\" || name === \"node:crypto\") return {};\n    if (!modules.has(name)) throw Error(\"Unexpected dependency \"+name);\n    return modules.get(name);\n  };\n  const instantiate = (name, body, extras={}) => {\n    const mod={exports:{}};\n    new Function(\"require\",\"module\",...Object.keys(extras),body.replace(/^#![^\\n]*\\n/,\"\"))(external,mod,...Object.values(extras));\n    modules.set(name,mod.exports);\n    return mod.exports;\n  };\n  let high = load(\"cloud-profile-high_horizon.cjs\");\n  high = high.replace(\"if (primeCache.has(n)) return primeCache.get(n);\",\n    \"if (primeCache.has(n)) return primeCache.get(n); if (primeCache.size>=49152) primeCache.clear();\");\n  const horizon = instantiate(\"./high_horizon.cjs\", high);\n  const check = instantiate(\"./high47.cjs\", load(\"cloud-profile-high47.cjs\")).check;\n\n  const packetPart=source.split(\"def packet : Packet :=\")[1].split(\"⟩\")[0];\n  const tokens=packetPart.match(/\\((?:\\.branch|\\.word|B|W)|0x[\\da-f]+|(?<=[W ])0(?=\\))|\\)/g);\n  let offset=0;\n  function tree() {\n    const kind=tokens[offset++];\n    let result;\n    if (kind===\"(B\" || kind===\"(.branch\") result=[tree(),tree()];\n    else if (kind===\"(W\" || kind===\"(.word\") result=BigInt(tokens[offset++]);\n    else throw Error(\"Unexpected packet token \"+kind);\n    if(tokens[offset++]!==\")\") throw Error(\"Unterminated packet\");\n    return result;\n  }\n  const trees=[tree(),tree()];\n  if(offset!==tokens.length) throw Error(\"Unused packet tokens\");\n  function packetBytes(root,length) {\n    const bytes=new Uint8Array(length);\n    for(let start=0;start<length;start+=512) {\n      let node=root, index=start/512;\n      while(Array.isArray(node)) {node=node[index%2];index=Math.floor(index/2);}\n      if(index) continue;\n      for(let k=0;k<512 && start+k<length;k++) {\n        bytes[start+k]=Number(node&255n); node>>=8n;\n      }\n    }\n    return bytes;\n  }\n  const meta={counts:[0,2,3,1,1,0,2,2,2,2,1,3,3,2,4,6,4],\n    symbols:[0,3,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,1,23,24,25,27,32,26,28,29,30,31,39,33,35,36,44],\n    cut_bits:727308,cut_bytes:Math.ceil(727308/8),sparse_bytes:46351};\n  const packet={cut:packetBytes(trees[0],meta.cut_bytes),sparse:packetBytes(trees[1],meta.sparse_bytes)};\n  const degreeSource=load(\"cloud-profile-47-degree-replay.cjs\").replace(\"const a=numericWords(src);\",\"const a=packetArrays;\");\n  const {DegreeReader}=instantiate(\"./47-degree-replay.cjs\",degreeSource,{packetArrays:packet});\n  const reader=new DegreeReader(source,meta);\n  [reader.bit,reader.byte,reader.index,reader.next]=checkpoint.position;\n\n  const profile=checkpoint.profile;\n  const slowFrequency=new Map(checkpoint.slow_frequency.map(([q,n])=>[q,n]));\n  const hints=new Map(JSON.parse(load(\"prime383-cached-files\").find(x=>x[0]===\"lookup-replay.json\")[1]).rows.map(row=>[row[1],row]));\n  let baselineArithmetic;\n  const observe=(q,phase,answer) => {\n    if(baselineArithmetic.comp(q)!==answer) throw Error(\"Changed classifier answer at \"+q);\n    profile.calls++;\n    profile[phase]=(profile[phase]||0)+1;\n    const key=q.toString();\n    if(phase===\"slow\") slowFrequency.set(key,(slowFrequency.get(key)||0)+1);\n    if(phase!==\"small\" && hints.has(key)) {\n      profile.hint_hits++;\n      if(hints.get(key)[3]!==answer) throw Error(\"Hint differs on demanded query \"+key);\n      if(phase===\"slow\") profile.hint_slow_hits++;\n    }\n  };\n  baselineArithmetic=instantiate(\"./baseline-verify.cjs\",load(\"cloud-profile-verify_847.cjs\")).arithmetic(load(\"cloud383-source\"));\n  let arithSource=load(\"cloud-profile-verify_847.cjs\").replace('A=table(\"w47BloomA\"), B=table(\"w47BloomB\")','late=table(\"residualFactors\")');\n  const start=arithSource.indexOf(\"  function comp(q) {\");\n  const end=arithSource.indexOf(\"  const min=\",start);\n  if(start<0||end<0) throw Error(\"Classifier not located\");\n  arithSource=arithSource.slice(0,start)+load(\"complete-factor-classifier\")+arithSource.slice(end);\n  const arithmetic=instantiate(\"./verify_847.cjs\",arithSource,{observe}).arithmetic(source);\n  return {reader,check,arithmetic,profile,slowFrequency};\n}\n");
store("complete-factor-checkpoint", {"source_sha256":"736e8b24ce75cfde83409139946f5b80a331a78e1e357aced88f43d3acbd72f1","position":[427409,26872,163417,163435],"stack":[{"state":{"level":41,"b":383,"c":0,"D":"70368744177664","X":[13,43,47,61,127,151,383]},"prior":752,"xs":["13","43","47","61","127","151","383"]}],"totals":{"states":0,"priced":0,"terminal":0,"edges":0,"congruences":0,"price_inequalities":0,"subsets_visited":0},"profile":{"calls":0,"small":0,"gcd":0,"explicit_divisor":0,"retained":0,"hint_hits":0,"hint_slow_hits":0},"slow_frequency":[],"batches":[]});
function runBatch(maxStates=400, milliseconds=8000) {
  const started=Date.now();
  const state=load("complete-factor-checkpoint");
  const begin=state.totals.states;
  const {reader,check,arithmetic,profile,slowFrequency}=new Function("load",load("complete-factor-build")+";return buildProfile;")(load)(load("divisor-source"),state);
  const sorted=xs=>xs.map(String).sort((a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(a)>BigInt(b)?1:0);
  while(state.stack.length && state.totals.states-begin<maxStates && Date.now()-started<milliseconds) {
    const {state:st,prior,xs:rawFactors}=state.stack.pop();
    const xs=rawFactors.map(BigInt);
    const row=reader.step(st,prior);
    if(!check(st,row)) throw Error("Numerical witness rejected at "+JSON.stringify(st));
    state.totals.states++;
    if(row.terminal) {
      if(BigInt(st.D)<6n*xs.reduce((a,b)=>a*b,1n)) throw Error("Wrong terminal");
      state.totals.terminal++;
      continue;
    }
    const prices=new Map(st.X.map((q,i)=>[String(q),BigInt(row.costs[i])]));
    const error=arithmetic.price(BigInt(st.b),BigInt(st.D),xs,BigInt(row.z),BigInt(row.H),BigInt(row.scale),xs.map(q=>prices.get(String(q))));
    if(error) throw Error("Original price rejected "+error+" at "+JSON.stringify(st));
    const children=arithmetic.successor(BigInt(st.b),BigInt(st.D),xs,BigInt(row.z)).sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
    if(children.length!==row.children.length) throw Error("Wrong successor count at "+JSON.stringify(st));
    for(let i=row.children.length-1;i>=0;i--) {
      const child=row.children[i], [q,denominator,childFactors]=children[i];
      if(String(child.b)!==String(q)||child.D!==String(denominator)||child.level!==st.level-1||
         JSON.stringify(sorted(child.X))!==JSON.stringify(sorted(childFactors)))
        throw Error("Exact successor mismatch at "+JSON.stringify(st));
      state.stack.push({state:child,prior:row.z,xs:childFactors.map(String)});
    }
    state.totals.priced++;
    state.totals.edges+=children.length;
  }
  for(const name of ["congruences","price_inequalities","subsets_visited"]) state.totals[name]+=arithmetic.metrics[name];
  state.position=reader.position();
  state.profile=profile;
  state.slow_frequency=Array.from(slowFrequency.entries());
  state.batches.push({states:state.totals.states-begin,wall_ms:Date.now()-started,position:state.position});
  if(!state.stack.length) {
    if(state.totals.states!==152084||state.totals.priced!==114793||state.totals.terminal!==37291||state.totals.edges!==152083||
       String(state.position)!=="727308,46178,278210,278210") throw Error("Incomplete final traversal");
    state.complete=true;
  }
  store("complete-factor-checkpoint",state);
  return {totals:state.totals,profile:state.profile,slow_distinct:state.slow_frequency.length,
    remaining_stack:state.stack.length,position:state.position,last:state.batches.at(-1),complete:state.complete||false};
}
while(!load("complete-factor-checkpoint").complete)runBatch(40000,10000);
const result=load("complete-factor-checkpoint");
result.inputs=inputs;
fs.writeFileSync(path.resolve(process.argv[3]),JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({states:result.totals.states,metrics:result.profile,position:result.position}));
