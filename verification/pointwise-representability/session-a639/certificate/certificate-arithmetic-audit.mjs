#!/usr/bin/env node
/**
 * Independent arithmetic reproduction of the exact Sun certificate.
 * This script is not a Lean checker and never marks the registered problem solved.
 * Usage: node certificate-arithmetic-audit.mjs CERTIFICATE ORIGINAL_CERTIFICATE GENERATE_PY GENERATION_JSON
 * The pure auditCertificate function was executed directly in functions.exec;
 * this filesystem wrapper is supplied for reproducibility.
 */
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

function auditCertificate(source, originalSource, generatorSource, generationRecord) {
  function list(name, src=source) {
    const escaped=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
    const match=src.match(new RegExp("(?:^|\\n)(?:private )?def "+escaped+"\\s*:[^:=\\n]+:=\\s*\\[([\\s\\S]*?)\\]"));
    if(!match) throw Error("Missing numeric literal list "+name);
    const residual=match[1].replace(/\(\d+(?:\s*,\s*\d+)+\)/g,"").replace(/[\s,]/g,"");
    if(residual) throw Error("Nonliteral input in "+name+": "+residual);
    return [...match[1].matchAll(/\((\d+(?:\s*,\s*\d+)+)\)/g)].map(m=>m[1].split(",").map(s=>Number(s.trim())));
  }
  function scalar(name,src=source) {
    const match=src.match(new RegExp("(?:^|\\n)def "+name+"\\s*:\\s*Nat\\s*:=\\s*(\\d+)\\s*(?:\\n|$)"));
    if(!match)throw Error("Missing Nat literal "+name);
    return BigInt(match[1]);
  }
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function assert(ok,label){if(!ok)throw Error(label);}
  function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
  function factors(n){const out=[];for(let q=2;q*q<=n;q++){let e=0;while(n%q===0){e++;n/=q;}if(e)out.push([q,e]);}if(n>1)out.push([n,1]);return out;}
  function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
  const prod=xs=>xs.reduce((a,b)=>a*b,1n);
  const sum=xs=>xs.reduce((a,b)=>a+b,0n);
  const asStrings=x=>JSON.parse(JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v));

  const rows=list("rows"), initial=list("initialLevels"), steps=list("steps");
  const coreRows=list("coreRows"), coreLevels=list("coreLevels"), axes=list("axes");
  const period=scalar("period"), bound=scalar("survivorLowerBound");
  const sourceInputsUnchanged = {};
  for(const name of ["rows","initialLevels","steps","coreRows","coreLevels","axes"]){
    sourceInputsUnchanged[name]=eq(list(name),list(name,originalSource));
    assert(sourceInputsUnchanged[name],"Original list changed: "+name);
  }
  for(const name of ["period","survivorLowerBound"]){
    sourceInputsUnchanged[name]=scalar(name)===scalar(name,originalSource);
    assert(sourceInputsUnchanged[name],"Original Nat changed: "+name);
  }

  // These small integer products are below 9239^2 < 2^53, hence exact in Number.
  // The multiplicative order is recomputed by direct modular iteration, independent
  // of the original generator's factor-reduction algorithm.
  const regeneratedRows=[];
  for(let p=7;p<=9239;p++){
    if(p%4!==3||!prime(p))continue;
    let residue=9%p, order=1;
    while(residue!==1){residue=(residue*9)%p;order++;assert(order<p,"Order iteration failed");}
    regeneratedRows.push([p,order]);
  }
  assert(eq(rows,regeneratedRows),"Prime/order table differs from independent regeneration");
  const levelMap=new Map();
  for(const [p,m] of rows)for(const[q,e] of factors(m))levelMap.set(q,Math.max(levelMap.get(q)||0,e));
  const regeneratedInitial=[...levelMap.entries()].sort((a,b)=>a[0]-b[0]);
  assert(eq(initial,regeneratedInitial),"Initial levels differ");
  const periodByFactors=prod(initial.map(([q,e])=>BigInt(q)**BigInt(e)));
  const periodByLcm=rows.reduce((a,[_,m])=>a/gcd(a,BigInt(m))*BigInt(m),1n);
  assert(period===periodByFactors&&period===periodByLcm,"Period does not equal product and lcm");
  assert(new Set(rows.map(([p])=>p)).size===575,"Prime rows duplicate");

  const workingLevels=new Map(initial), regeneratedSteps=[], states=[[rows.slice(),initial.map(x=>x.slice())]];
  let remaining=rows.slice();
  while(workingLevels.size){
    const eligible=[];
    for(const[q,e]of workingLevels){
      const modulus=BigInt(q)**BigInt(e);
      const k=remaining.reduce((n,[p,m])=>n+(BigInt(m)%modulus===0n?1:0),0);
      if(k<q)eligible.push([q,e,k]);
    }
    if(!eligible.length)break;
    eligible.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
    const [q,e,k]=eligible.at(-1), modulus=BigInt(q)**BigInt(e);
    regeneratedSteps.push([q,e,k]);
    remaining=remaining.filter(([p,m])=>BigInt(m)%modulus!==0n);
    if(e===1)workingLevels.delete(q);else workingLevels.set(q,e-1);
    states.push([remaining.slice(),[...workingLevels.entries()].sort((a,b)=>a[0]-b[0])]);
  }
  assert(eq(steps,regeneratedSteps),"Peeling schedule differs from greedy maximum selection");
  assert(eq(coreRows,remaining),"Core rows differ from peeling remainder");
  assert(eq(coreLevels,[...workingLevels.entries()].sort((a,b)=>a[0]-b[0])),"Core levels differ");
  const chunks=Array.from({length:29},(_,i)=>list("steps"+i));
  assert(eq(chunks.flat(),steps),"Chunk steps differ");
  const chunkStates=[];
  for(let i=1;i<29;i++){
    assert(eq(list("rows"+i),states[i*8][0]),"Wrong rows checkpoint "+i);
    assert(eq(list("levels"+i),states[i*8][1]),"Wrong levels checkpoint "+i);
    chunkStates.push({afterSteps:i*8,rowCount:states[i*8][0].length,levelCount:states[i*8][1].length});
  }
  const charged=sum(steps.map(s=>BigInt(s[2])));
  const allBudgets=steps.every(([q,e,k])=>q>1&&e>0&&k<q);
  assert(allBudgets,"Digit budget failure");
  assert(charged+BigInt(coreRows.length)===BigInt(rows.length),"Charge accounting failure");

  const corePeriod=prod(coreLevels.map(([q,e])=>BigInt(q)**BigInt(e)));
  assert(corePeriod===2027025n,"Core period mismatch");
  assert(rows.every(([p,m])=>m>1&&period%BigInt(m)===0n),"Some full table modulus does not divide period");
  assert(coreRows.every(([p,m])=>m>1&&corePeriod%BigInt(m)===0n),"Some core modulus does not divide core period");
  assert(eq(axes.map(([q,e])=>[q,e]),coreLevels),"Axes do not match core levels");

  const axisDetails=axes.map(([q,e,L])=>{
    const size=BigInt(q)**BigInt(e);
    const pureRows=coreRows.filter(([p,m])=>size%BigInt(m)===0n);
    const loss=sum(pureRows.map(([p,m])=>size/BigInt(m)));
    assert(L>0&&BigInt(L)+loss===size,"Axis lower bound mismatch at "+q);
    return {prime:q,exponent:e,size,lowerBound:BigInt(L),pureRows,pureModuli:pureRows.map(x=>x[1]),loss};
  });
  function exponentAt(q,m,E){
    for(let e=E;e>0;e--)if(BigInt(m)%(BigInt(q)**BigInt(e))===0n)return e;
    return 0;
  }
  function isPure([p,m]){return axes.some(([q,e,L])=>(BigInt(q)**BigInt(e))%BigInt(m)===0n);}
  const mixedRows=coreRows.filter(r=>!isPure(r));
  const pureRows=coreRows.filter(isPure);
  assert(coreRows.every(([p,m])=>(factors(m).length===1)===isPure([p,m])),"Pure classifier differs from factorization");
  const mixedDetails=mixedRows.map(([p,m])=>{
    const weights=axes.map(([q,e,L])=>{
      if(m%q!==0)return BigInt(L);
      const cap=BigInt(q)**BigInt(e-exponentAt(q,m,e));
      return cap<BigInt(L)?cap:BigInt(L);
    });
    const weight=prod(weights);
    // Independently compute the rational penalty from the generator's factors,
    // and check against the integer normalized weight.
    let numerator=1n,denominator=1n;
    const factorization=new Map(factors(m));
    for(const[q,e,L]of axes){
      if(!factorization.has(q))continue;
      const cap=BigInt(q)**BigInt(e-factorization.get(q));
      if(cap<BigInt(L)){numerator*=cap;denominator*=BigInt(L);}
    }
    const fullProduct=prod(axes.map(a=>BigInt(a[2])));
    assert(weight*denominator===fullProduct*numerator,"Normalized weight differs at prime "+p);
    return {prime:p,modulus:m,axisWeights:weights,weight};
  });
  const coreProduct=prod(axes.map(a=>BigInt(a[2])));
  const mixedBudget=sum(mixedDetails.map(x=>x.weight));
  const slack=coreProduct-mixedBudget;
  assert(coreProduct===494208n&&mixedBudget===493473n&&slack===735n,"Core normalized budget mismatch");
  assert(mixedBudget<coreProduct,"Core budget not strict");
  const slackGcd=gcd(slack,coreProduct);
  assert(slack/slackGcd===245n&&coreProduct/slackGcd===164736n,"Reduced conditional slack mismatch");
  const restoration=prod(steps.map(([q,e,k])=>BigInt(Math.max(0,q-k))));
  assert(735n*restoration===bound,"Restoration factor mismatch");
  assert(0n<bound&&bound<=period,"Final positive bound mismatch");

  // Reconstruct the current generator's exact emitted Lean text using the
  // independently regenerated data and states.
  const templateMatch=generatorSource.match(/source = '''([\s\S]*?)'''\n\nCHUNK_SIZE = 8/);
  assert(!!templateMatch,"Generator template not recognized");
  function tuple(v){return "("+v.join(", ")+")";}
  function leanList(values){const groups=[];for(let i=0;i<values.length;i+=8)groups.push(values.slice(i,i+8).map(tuple).join(", "));return "["+groups.join(",\n   ")+"]";}
  function flatList(values){return "["+values.map(tuple).join(", ")+"]";}
  const blockCount=29;
  const rowName=i=>i===0?"rows":i===blockCount?"coreRows":"rows"+i;
  const levelName=i=>i===0?"initialLevels":i===blockCount?"coreLevels":"levels"+i;
  let generatedChunks="\n/- Each closed chunk checks at most eight unchanged peeling transitions. -/\n";
  for(let i=1;i<blockCount;i++){
    const[rr,ll]=states[i*8];
    generatedChunks+="private def rows"+i+" : List Row := "+flatList(rr)+"\n\n";
    generatedChunks+="private def levels"+i+" : List Level := "+flatList(ll)+"\n\n";
  }
  for(let i=0;i<blockCount;i++)generatedChunks+="private def steps"+i+" : List Step := "+flatList(steps.slice(i*8,(i+1)*8))+"\n\n";
  for(let i=0;i<blockCount;i++){
    generatedChunks+="set_option maxRecDepth 20000 in\nset_option maxHeartbeats 20000000 in\nprivate theorem chunk"+i+"_verified :\n    checkSegment "+rowName(i+1)+" "+levelName(i+1)+" "+rowName(i)+" "+levelName(i)+" steps"+i+" = true := by\n  decide +kernel\n\n";
  }
  generatedChunks+="theorem peeling_verified : checkPeeling rows initialLevels steps = true := by\n  have h28 := chunk28_verified\n";
  for(let i=27;i>=0;i--){
    const tail=Array.from({length:28-i},(_,j)=>"steps"+(i+1+j)).join(" ++ ");
    generatedChunks+="  have h"+i+" := checkSegment_append steps"+i+" ("+tail+")\n    "+rowName(i)+" "+rowName(i+1)+" coreRows "+levelName(i)+" "+levelName(i+1)+" coreLevels chunk"+i+"_verified h"+(i+1)+"\n";
  }
  generatedChunks+="  exact h0\n\n";
  const replacements={"__CHUNKS__":generatedChunks,"__ROWS__":leanList(rows),"__INITIAL__":leanList(initial),"__STEPS__":leanList(steps),"__CORE__":leanList(coreRows),"__CORELEVELS__":leanList(coreLevels),"__AXES__":leanList(axes),"__PERIOD__":period.toString(),"__BOUND__":bound.toString()};
  let generated=templateMatch[1];
  for(const[key,value]of Object.entries(replacements))generated=generated.split(key).join(value);
  assert(generated===source,"Generator template/text differs from committed source");
  const expectedRecord={rows:rows.length,peeled_digits:steps.length,charged_constraints:Number(charged),core_constraints:coreRows.length,core_product:Number(coreProduct),mixed_budget:Number(mixedBudget),core_slack:Number(slack),period:period.toString(),survivor_lower_bound:bound.toString(),proof_chunk_size:8,proof_chunk_count:29,core_levels:coreLevels,axes};
  for(const[key,value]of Object.entries(expectedRecord))assert(eq(generationRecord[key],value),"Generation record mismatch: "+key);

  return asStrings({
    kind:"independent_exact_arithmetic_audit",
    session:"sess-20261210-0037-a639",
    source_commit:"2882236bd19b53a7b6a36465e176a75ef3558218",
    source_blob:"31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f",
    original_source_blob:"3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0",
    generator_blob:"de24030ce747fbf6e6479a35eedde719965eed30",
    original_generator_blob:"c9171b6f8cd0c13a7a6f6c4de1103168f0214fa7",
    arithmetic_status:"passed",
    lean_acceptance:false,
    registered_problem_solved:false,
    method:"Independent prime sieve and direct order iteration; independent greedy peeling; BigInt product, lcm, modulus, loss, weight, restoration and positivity arithmetic; exact generator-template regeneration.",
    original_inputs_unchanged:sourceInputsUnchanged,
    regenerated_input_rows:regeneratedRows.length,
    initial_prime_power_axes:initial.length,
    period_by_product_and_lcm:period,
    period_decimal_digits:period.toString().length,
    step_count:steps.length,
    step_budgets_passed:allBudgets,
    charged_constraints:charged,
    core_rows:coreRows.length,
    core_period:corePeriod,
    pure_core_rows:pureRows.length,
    mixed_core_rows:mixedRows.length,
    axis_details:axisDetails,
    mixed_details:mixedDetails,
    core_product:coreProduct,mixed_budget:mixedBudget,core_slack:slack,
    reduced_conditional_slack:{numerator:slack/slackGcd,denominator:coreProduct/slackGcd},
    restoration_factor:restoration,survivor_lower_bound:bound,
    survivor_lower_bound_decimal_digits:bound.toString().length,
    positive_and_bounded:true,
    all_575_moduli_divide_period:true,
    all_48_core_moduli_divide_core_period:true,
    all_29_chunk_states_match:true,
    chunk_checkpoints:chunkStates,
    exact_generator_output_matches_source:true,
    generation_record_numeric_fields_match:true,
    limitations:["No Lean compiler or kernel replay was run in this audit.","This audit does not formally prove prime-order semantics, capacity/CRT bridges, or the registered conjecture."]
  });
}

const args = process.argv.slice(2);
if (args.length !== 4) throw new Error("Expected CERTIFICATE ORIGINAL_CERTIFICATE GENERATE_PY GENERATION_JSON");
const raw = args.map(path => readFileSync(path));
const gitBlob = bytes => createHash("sha1").update(Buffer.from("blob " + bytes.length + "\0")).update(bytes).digest("hex");
const expected = ["31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f", "3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0", "de24030ce747fbf6e6479a35eedde719965eed30", "7243acca1d287c29db2dbf38b1d6b79d15e770cb"];
for (let i = 0; i < raw.length; i++) {
  if (gitBlob(raw[i]) !== expected[i]) throw new Error("Input Git blob mismatch: " + args[i]);
}
const text = raw.map(bytes => bytes.toString("utf8"));
const generation = JSON.parse(text[3]);
if (createHash("sha256").update(raw[0]).digest("hex") !== generation.generated_source_sha256) {
  throw new Error("Generated-source SHA256 differs from generation record");
}
function compareOriginalSemantics(source, originalSource) {
  function declaration(src, name) {
    const match = src.match(new RegExp("(?:^|\\n)def " + name + "\\b[\\s\\S]*?(?=\\n\\n|$)"));
    if (!match) throw new Error("Missing semantic definition: " + name);
    return match[0].trim();
  }
  const names = ["levelAt", "containsDigit", "remainingRows", "remainingLevels",
    "levelProduct", "pureFor", "axisLoss", "isPure", "exponentAt",
    "axisWeight", "mixedWeight", "coreProduct", "mixedBudget"];
  const unchanged = Object.fromEntries(names.map(name => [
    name, declaration(source, name) === declaration(originalSource, name)
  ]));
  for (const [name, equal] of Object.entries(unchanged)) {
    if (!equal) throw new Error("Original semantic definition changed: " + name);
  }
  const oldBody = declaration(originalSource, "checkPeeling").split(": List Step → Bool")[1];
  const newBody = declaration(source, "checkSegment").split(": List Step → Bool")[1]
    .replaceAll("endRows", "coreRows").replaceAll("endLevels", "coreLevels")
    .replaceAll("checkSegment coreRows coreLevels", "checkPeeling");
  if (oldBody !== newBody) throw new Error("Specialized checker recursive body changed");
  return {original_helper_definitions_unchanged: unchanged,
    specialized_checker_recursive_body_unchanged: true};
}

const preservation = compareOriginalSemantics(text[0], text[1]);
const result = auditCertificate(text[0], text[1], text[2], generation);
Object.assign(result, preservation);
result.executed_using = "Node.js " + process.version;
result.audit_utc = new Date().toISOString();
result.input_git_blob_bindings = expected;
result.generated_source_sha256_matches_record = true;
console.log(JSON.stringify(result, null, 2));
