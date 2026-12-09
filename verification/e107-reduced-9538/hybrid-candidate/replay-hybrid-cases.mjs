import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";

// Run from a math-work clone that contains the immutable Git objects below:
// node path/to/replay-hybrid-cases.mjs
function blob(sha) {
  const raw = execFileSync("git", ["cat-file","blob",sha]);
  const identity = createHash("sha1").update("blob " + raw.length + "\0").update(raw).digest("hex");
  if (identity !== sha) throw Error("Git blob identity mismatch " + sha);
  return raw;
}
const ids = {
  hybrid:"1a3aa2219b5107c50d3250f73a970304d3cea47d",frozen:"c9d12311698561220a7a5b603fd4a07b77350d93",
  expanded:"b789ff0104bad192789a51639589a419bcf8550c",snippet:"9242821fd5bf17e51af9fab5d6d01347207c233b",
  originalReceipt:"c0cae20a597531aea7a7b713cdb4e1b21dcd3ecd",compactReceipt:"caadccaa81d0db61e40e78b1ad3dc3ff53308933"
};
const sources = Object.fromEntries(Object.entries(ids).map(([k,id])=>[k,blob(id).toString("utf8")]));
if(createHash("sha256").update(sources.hybrid).digest("hex") !== "9dc0a4b2b8a3b3e4de4b8fd0a75a7db2e663d9bf90a9dbb618cd30065799403f") throw Error("hybrid SHA256 mismatch");
const verifiedFormula = blob("386323fa3458c8446a0c18aab5e9120db7e35787");
const {encode16,admissible} = await import("data:text/javascript;base64," + verifiedFormula.toString("base64"));

function makeInputs(frozen, encode16, admissible) {
  const getArray = (name, parse = Number) =>
    frozen.match(new RegExp("def " + name + " : Array Nat := #\\[([^\\]]*)\\]"))[1].split(",").map(x => parse(x.trim()));
  const lengths = getArray("lengths"), packed = getArray("words", BigInt);
  const first = getArray("first"), after = getArray("after"), symbols = getArray("symbols"), offsets = getArray("offset");
  const words = getArray("validWords");
  if (words.join(",") !== admissible().join(",") || words.length !== 990 || lengths.length !== 990 || packed.length !== 990)
    throw Error("frozen word/decision domain");
  const unitText = frozen.split("private def unitsAt")[1].split("private def declared")[0];
  const unitPairs = Array.from(unitText.matchAll(/if w\.testBit (\d+) then (\d+) else (\d+)/g),
    m => [Number(m[1]), Number(m[2]), Number(m[3])]);
  if (unitPairs.length !== 14) throw Error("unit count");
  const {clauses} = encode16();
  const mask = BigInt(frozen.match(/def selectedMask : Nat := (0x[0-9a-f]+)/)[1]);
  const raw = clauses.filter((_, i) => Boolean(mask >> BigInt(i) & 1n))
    .map(row => row.map(l => 2 * Math.abs(l) + (l < 0 ? 1 : 0)));
  if (raw.length !== 9538) throw Error("selected row count");
  function inputs(k) {
    const units = unitPairs.map(([bit, yes, no]) => words[k] >> bit & 1 ? yes : no);
    let x = packed[k];
    const choices = [];
    for (let i = 0; i < lengths[k]; i++) {
      let code = 0, found = false;
      for (let len = 1; len <= 17; len++) {
        code = 2 * code + Number(x & 1n);
        x >>= 1n;
        if (first[len] <= code && code < after[len]) {
          choices.push(symbols[offsets[len] + code - first[len]]);
          found = true;
          break;
        }
      }
      if (!found) throw Error("Huffman decode failure " + k + "/" + i);
    }
    return {word: words[k], units, choices};
  }
  return {raw, inputs};
}

function replayCase(raw, units, choices, collected) {
  const clauses = raw.map(c => c.slice());
  const db = raw.slice();
  const watches = Array.from({length: 3852}, () => []);
  const value = new Uint16Array(1926), level = new Uint16Array(1926), why = new Uint32Array(1926);
  const trail = [], bounds = [];
  let head = 0, branch = 0, conflicts = 0, references = 0, resolutionSteps = 0;
  let sinceRestart = 0, restartAt = 72, restarts = 0;
  function assign(lit, reason) {
    const v = lit >> 1;
    if (value[v]) return;
    value[v] = lit;
    level[v] = bounds.length;
    why[v] = reason;
    trail.push(lit);
  }
  function attach(i) {
    if (clauses[i].length >= 2) {
      watches[clauses[i][0]].push(i);
      watches[clauses[i][1]].push(i);
    }
  }
  for (let i = 0; i < raw.length; i++) {
    if (raw[i].length === 1) assign(raw[i][0], i + 1);
    attach(i);
  }
  for (const l of units) {
    const entry = [l];
    db.push(entry);
    clauses.push(entry);
    assign(l, clauses.length);
  }
  function propagate() {
    for (let step = 0; step < value.length && head < trail.length; step++) {
      const bad = trail[head++] ^ 1;
      const visit = watches[bad], kept = [];
      for (let j = 0; j < visit.length; j++) {
        const k = visit[j], c = clauses[k];
        if (c[0] === bad) [c[0], c[1]] = [c[1], c[0]];
        const a = c[0];
        if (value[a >> 1] === a) { kept.push(k); continue; }
        let shifted = false;
        for (let q = 2; q < c.length; q++) {
          const x = c[q];
          if (value[x >> 1] !== (x ^ 1)) {
            c[q] = bad;
            c[1] = x;
            watches[x].push(k);
            shifted = true;
            break;
          }
        }
        if (shifted) continue;
        kept.push(k);
        if (value[a >> 1] === (a ^ 1)) {
          watches[bad] = kept.concat(visit.slice(j + 1));
          return k;
        }
        assign(a, k + 1);
      }
      watches[bad] = kept;
    }
    return -1;
  }
  function analyze(k) {
    const seen = new Set();
    let nTop = 0, cursor = trail.length, u = 0;
    const ls = [0];
    for (let iter = 0; iter <= trail.length; iter++) {
      for (const l of clauses[k]) {
        const v = l >> 1;
        if (v !== (u >> 1) && !seen.has(v) && level[v]) {
          seen.add(v);
          if (level[v] === bounds.length) nTop++;
          else ls.push(l);
        }
      }
      while (cursor > 0) {
        u = trail[--cursor];
        if (seen.has(u >> 1)) break;
      }
      if (!seen.delete(u >> 1) || nTop === 0) throw Error("analysis invariant");
      nTop--;
      if (nTop === 0) break;
      k = why[u >> 1] - 1;
      if (k < 0) throw Error("missing reason in analysis");
    }
    ls[0] = u ^ 1;
    let jump = 0, pivot = 1;
    for (let i = 1; i < ls.length; i++) {
      const lev = level[ls[i] >> 1];
      if (jump < lev) { jump = lev; pivot = i; }
    }
    if (pivot > 1) [ls[1], ls[pivot]] = [ls[pivot], ls[1]];
    return [ls, jump];
  }
  function back(to) {
    if (bounds.length <= to) return;
    const cut = bounds[to];
    for (let i = cut; i < trail.length; i++) {
      const v = trail[i] >> 1;
      value[v] = level[v] = why[v] = 0;
    }
    trail.length = cut;
    bounds.length = to;
    head = cut;
  }
  function explainAndVerify(k, target) {
    const wanted = new Set(target);
    if(collected) collected.push([k]);
    const live = new Set(db[k]);
    references++;
    for (let j = trail.length - 1; j >= 0; j--) {
      const l = trail[j], bad = l ^ 1;
      if (wanted.has(bad) || !live.has(bad)) continue;
      const id = why[l >> 1] - 1;
      if (id < 0 || id >= db.length) throw Error("missing premise");
      const parent = db[id];
      if(collected) collected[collected.length-1].push(id);
      let count = 0;
      for (const p of parent) if (live.has(p ^ 1)) {
        if (p !== l) throw Error("extra resolution pivot");
        count++;
      }
      if (count !== 1) throw Error("missing resolution pivot");
      live.delete(bad);
      for (const p of parent) if (p !== l) live.add(p);
      references++;
      resolutionSteps++;
    }
    for (const p of live) if (!wanted.has(p)) throw Error("unjustified weakening");
    // The exact union with target is Fleet107.Clause.both. The unique opposite
    // pivot above also makes the original direction/log2 cut unambiguous.
    db.push(target.slice());
  }
  for (let t = 0; t < choices.length + 4096; t++) {
    const k = propagate();
    if (k >= 0) {
      conflicts++;
      if (!bounds.length) {
        explainAndVerify(k, []);
        if (db[db.length - 1].length !== 0 || branch !== choices.length)
          throw Error("final clause or unused decisions");
        return {decisions: branch, conflicts, references, resolutionSteps, restarts};
      }
      const [learned, jump] = analyze(k);
      explainAndVerify(k, learned);
      back(jump);
      const id = clauses.length;
      clauses.push(learned);
      attach(id);
      assign(learned[0], id + 1);
      if (++sinceRestart >= restartAt) {
        back(0);
        restarts++;
        const low = ((restarts ^ (restarts - 1)) >> 1) + 1;
        restartAt = 64 + 32 * low;
        sinceRestart = 0;
      }
    } else {
      if (branch === choices.length) throw Error("search ended before final conflict");
      const l = choices[branch++];
      if (l < 2 || l > 3851 || value[l >> 1]) throw Error("invalid decision " + branch);
      bounds.push(trail.length);
      assign(l, 0);
    }
  }
  throw Error("search fuel exhausted");
}

function directProof(raw,units,parents) {
  const get=(i)=>{
    if (!Number.isSafeInteger(i) || i<0 || i>=raw.length+units.length) throw Error("invalid compact index");
    const ls=i<raw.length?raw[i]:[units[i-raw.length]];
    let pos=0n,neg=0n;
    for(const l of ls){
      const mask=1n<<BigInt(l>>1);
      if((l&1)===0)pos|=mask;else neg|=mask;
    }
    return [pos,neg];
  };
  if(!parents.length)throw Error("empty compact trace");
  let [pos,neg]=get(parents[0]);
  for(const id of parents.slice(1)){
    const [otherPos,otherNeg]=get(id);
    const f=pos&otherNeg,r=otherPos&neg;
    const pivot=f||r;
    if(!pivot || (pivot&(pivot-1n))!==0n || (f!==0n&&r!==0n))
      throw Error("zero or multiple pivot");
    // The only set bit is 2^floor(log2 pivot), the original resolver's mask.
    if(f){pos=(pos^pivot)|otherPos;neg=neg|(otherNeg^pivot);}
    else {pos=(otherPos^pivot)|pos;neg=otherNeg|(neg^pivot);}
  }
  if(pos!==0n||neg!==0n)throw Error("nonempty compact result");
  return {conflicts:1,references:parents.length,resolutionSteps:parents.length-1};
}

function decodeHybrid(hybrid, frozen, expanded, snippet) {
  if (!hybrid.includes(snippet)) throw Error("snippet absent from candidate");
  const prefixMarker = "\nprivate def selectedRaw := E107VerifiedSelection.select selectedMask raw\n\n";
  const pi = frozen.indexOf(prefixMarker) + prefixMarker.length;
  if (pi < prefixMarker.length || hybrid.slice(0,pi) !== frozen.slice(0,pi)) throw Error("solver changed");
  const mask = BigInt(hybrid.match(/private def compactCaseMask : Nat := (0x[0-9a-f]+)/)[1]);
  const table = BigInt(hybrid.match(/private def compactCaseTable : Nat := (0x[0-9a-f]+)/)[1]);
  const data = hybrid.match(/private def compactChainData : Array Nat := #\[([^\]]+)\]/)[1].split(",").map(x => BigInt(x.trim()));
  if (mask >> 990n || table >> (15n * 101n) || data.length > 32) throw Error("packed bound");
  const expandedCases = new Map(Array.from(expanded.matchAll(/⟨(\d+),\s*(\d+),\s*\[([\d,]+)\]⟩/g),
    m=>[Number(m[1]), {word:Number(m[2]), parents:m[3].split(",").map(Number)}]));
  if (expandedCases.size !== 101) throw Error("expanded case table");
  const all = [];
  for(let index=0;index<990;index++){
    const parents=[];
    if(((mask>>BigInt(index))&1n)!==0n){
      let lo=0,hi=101;
      for(let fuel=7;fuel>0;fuel--){
        const mid=Math.floor((lo+hi)/2);
        const row=Number(table>>BigInt(15*mid)&32767n), key=Math.floor(row/32);
        if(index===key){
          let word=data[row%32]??0n;
          const length=Number(word%256n);
          word>>=8n;
          for(let j=0;j<length;j++){parents.push(Number(word%16384n));word>>=14n;}
          if(word!==0n)throw Error("unused high bits "+index);
          break;
        }
        if(index<key)hi=mid;else lo=mid+1;
      }
    }
    const expandedCase=expandedCases.get(index);
    if ((expandedCase?.parents.join(",")??"")!==parents.join(",") || Boolean(expandedCase)!==Boolean(parents.length)) {
      throw Error("lookup differs from expanded candidate "+index);
    }
    all.push(parents);
  }
  return {parents:all, expandedCases, distinctChains:data.length};
}

function verifyHybrid(artifacts, encode16, admissible, makeInputs, replayCase, directProof, decodeHybrid) {
  const {hybrid, frozen, expanded, snippet, originalReceipt, compactReceipt} = artifacts;
  const {raw, inputs} = makeInputs(hybrid, encode16, admissible);
  const {parents, expandedCases, distinctChains} = decodeHybrid(hybrid, frozen, expanded, snippet);
  const baseline = JSON.parse(originalReceipt), direct = JSON.parse(compactReceipt);
  const fields = ["decisions","conflicts","references","resolutionSteps","restarts"];
  const directOriginal = [], directAlternative = [], fallback = [], all = [], diff = [], changedLength = [];
  const summarize = cases => Object.fromEntries(fields.map(k => [k,cases.reduce((s,c)=>s+c[k],0)]));
  for (let i=0; i<990; i++){
    const {word,units,choices}=inputs(i);
    const chain=parents[i], collect=chain.length ? [] : null;
    const old=replayCase(raw,units,choices,collect);
    const original=baseline.cases[i];
    if(original[0]!==i||original[1]!==word||fields.some((k,j)=>old[k]!==original[j+2])) throw Error("frozen replay "+i);
    if(chain.length){
      if(choices.length || collect.length!==1 || word!==expandedCases.get(i).word) throw Error("direct-case mismatch "+i);
      const alternative={...old,...directProof(raw,units,chain)};
      if(collect[0].join(",")!==chain.join(","))diff.push(i);
      if(collect[0].length!==chain.length)changedLength.push([i,collect[0].length,chain.length]);
      directOriginal.push(old);
      directAlternative.push(alternative);
      all.push(alternative);
    }else{
      if(!choices.length)throw Error("unexpected zero-choice fallback "+i);
      fallback.push(old);
      all.push(old);
    }
  }
  const shortTotals=summarize(directAlternative);
  if(baseline.finalEmptyClauses!==990||direct.emptyFinalClauses!==directAlternative.length||direct.resolutionSteps!==shortTotals.resolutionSteps||direct.parentReferences!==shortTotals.references)throw Error("published receipt mismatch");
  return {
    kind:"Independent numeric replay bound to the complete registered hybrid candidate; Lean elaboration and stock checking are separate",
    hybridGitBlob:"1a3aa2219b5107c50d3250f73a970304d3cea47d",
    hybridSHA256:"9dc0a4b2b8a3b3e4de4b8fd0a75a7db2e663d9bf90a9dbb618cd30065799403f",
    compactSnippetGitBlob:"9242821fd5bf17e51af9fab5d6d01347207c233b",
    frozenGitBlob:"c9d12311698561220a7a5b603fd4a07b77350d93",
    expandedGitBlob:"b789ff0104bad192789a51639589a419bcf8550c",
    originalReplayGitBlob:"c0cae20a597531aea7a7b713cdb4e1b21dcd3ecd",
    expandedReplayGitBlob:"caadccaa81d0db61e40e78b1ad3dc3ff53308933",
    formulaGitBlob:"386323fa3458c8446a0c18aab5e9120db7e35787",
    casesChecked:all.length,finalEmptyClauses:all.length,selectedRows:raw.length,
    directCaseCount:directAlternative.length,reconstructedCaseCount:fallback.length,
    distinctCompactChains:distinctChains,packedLookupsChecked:parents.length,
    directOriginal:summarize(directOriginal),directReplacement:shortTotals,
    reconstructed:summarize(fallback),total:summarize(all),
    alternativeParentSequenceIndices:diff,changedParentLengths:changedLength
  };
}

const receipt = verifyHybrid(sources, encode16, admissible, makeInputs, replayCase, directProof, decodeHybrid);
console.log(JSON.stringify(receipt,null,2));
