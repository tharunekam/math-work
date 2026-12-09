#!/usr/bin/env node
import fs from 'node:fs';
import crypto from 'node:crypto';

// node compact-unit-chains.mjs PackedUnitCases.lean V6.lean CompactParents.lean
// The original registered candidate supplies the ordered list of 990 sign words.
function buildCompact(unitSource) {
  const section = unitSource.match(/def zeroCases : List Sample := \[([\s\S]*?⟩)\]/);
  if (!section) throw Error("Missing zeroCases declaration");
  const cases = Array.from(section[1].matchAll(/⟨(\d+),\s*(\d+),\s*\[([\d,]+)\]⟩/g),
    m => ({index:Number(m[1]), parents:m[3].split(",").map(Number)}));
  if (cases.length !== 101) throw Error("Expected exactly 101 cases");
  const chains = [], byList = new Map(), entries = [];
  let mask = 0n;
  for (const c of cases) {
    if (c.index >= 990 || (entries.length && c.index <= entries.at(-1)[0])) throw Error("Unsorted or invalid case");
    if (!c.parents.length || c.parents.length >= 256 || c.parents.some(p => p < 0 || p >= 16384)) throw Error("Invalid parent chain");
    const key = c.parents.join(",");
    if (!byList.has(key)) { byList.set(key, chains.length); chains.push(c.parents); }
    entries.push([c.index, byList.get(key)]);
    mask |= 1n << BigInt(c.index);
  }
  if (chains.length !== 32) throw Error("Expected 32 distinct chains");
  const pack = (values, width) => values.reduceRight((w,x) => (w << BigInt(width)) + BigInt(x), 0n);
  const table = pack(entries.map(([i,k]) => 32*i+k), 15);
  const groups = chains.map(p => "  0x"+((pack(p,14)<<8n)+BigInt(p.length)).toString(16)).join(",\n");
  return `private def compactChainData : Array Nat := #[\n${groups}]\n\nprivate def compactCaseTable : Nat := 0x${table.toString(16)}\nprivate def compactCaseMask : Nat := 0x${mask.toString(16)}\n\nprivate def compactUnpack : Nat → Nat → List Nat\n  | 0, _ => []\n  | n + 1, w => (w % 16384) :: compactUnpack n (w >>> 14)\n\nprivate def compactFind (i : Nat) : Nat → Nat → Nat → List Nat\n  | 0, _, _ => []\n  | n + 1, lo, hi =>\n    let mid := (lo + hi) / 2\n    let row := (compactCaseTable >>> (15 * mid)) % 32768\n    let k := row / 32\n    if i = k then\n      let w := compactChainData[row % 32]?.getD 0\n      compactUnpack (w % 256) (w >>> 8)\n    else if i < k then compactFind i n lo mid\n    else compactFind i n (mid + 1) hi\n\nprivate def compactParents (i : Nat) : List Nat :=\n  if compactCaseMask.testBit i then compactFind i 7 0 101 else []\n`;
}

function verifyCompact(snippet,unitSource,candidate) {
  const rows = unitSource.split("\n").filter(l => /^\s*⟨\d+,\s*\d+,\s*\[[\d,]+\]⟩[,\]]?\s*$/.test(l));
  const wordList = candidate.match(/def validWords : Array Nat := #\[([0-9,\s]+)\]/);
  if (!wordList) throw Error("Original validWords table missing");
  const words = JSON.parse("["+wordList[1]+"]");
  const orig = new Map(rows.map(l => {
    const [,idx,word,parents] = l.match(/⟨(\d+),\s*(\d+),\s*\[([\d,]+)\]⟩/);
    if (words[Number(idx)] !== Number(word)) throw Error("Original word differs at "+idx);
    return [Number(idx),JSON.parse("["+parents+"]")];
  }));
  const raw = snippet.match(/compactChainData : Array Nat := #\[([\s\S]*?)\]/)[1].match(/0x[0-9a-f]+/g).map(BigInt);
  const table = BigInt(snippet.match(/compactCaseTable : Nat := (0x[0-9a-f]+)/)[1]);
  const mask = BigInt(snippet.match(/compactCaseMask : Nat := (0x[0-9a-f]+)/)[1]);
  const chains = raw.map(n => {
    const size = Number(n%256n), ids = [];
    let value = n/256n;
    for (let j=0;j<size;j++) { ids.push(Number(value%16384n)); value/=16384n; }
    if (value !== 0n) throw Error("Trailing bits in chain");
    return ids;
  });
  const dict = new Map();
  let n = table;
  for (let i=0;i<101;i++) {
    const entry=Number(n%32768n), key=Math.floor(entry/32);
    if (dict.has(key)) throw Error("Repeated case index");
    dict.set(key,chains[entry%32]); n/=32768n;
  }
  if (n!==0n || orig.size!==101 || raw.length!==32 || words.length!==990 || (mask>>990n)!==0n) throw Error("Wrong table dimensions");
  let maxProbes=0;
  for (let i=0;i<990;i++) {
    const present=Boolean((mask/(2n**BigInt(i)))%2n);
    if (present!==dict.has(i) || present!==orig.has(i)) throw Error("Wrong membership at "+i);
    let found=[],lo=0,hi=101;
    if (present) for (let fuel=7;fuel>0;fuel--) {
      const mid=Math.floor((lo+hi)/2), row=Number(table/(32768n**BigInt(mid))%32768n), key=Math.floor(row/32);
      if (i===key) { found=chains[row%32]; maxProbes=Math.max(maxProbes,8-fuel); break; }
      if (i<key) hi=mid; else lo=mid+1;
    }
    if (JSON.stringify(found)!==JSON.stringify(orig.get(i)||[]) || JSON.stringify(found)!==JSON.stringify(dict.get(i)||[])) throw Error("Wrong parents at "+i);
  }
  return {candidateCases:words.length, unitCases:orig.size, absentCases:words.length-orig.size, uniqueChains:chains.length, uniqueChainParents:chains.reduce((n,c)=>n+c.length,0), totalParents:[...orig.values()].reduce((n,c)=>n+c.length,0), maxProbes};
}

function replayPacked(snippet,source,candidate) {
  const chunks=Array.from(source.matchAll(/def chunk(\d+) : Nat := (0x[0-9a-f]+)/g),m=>[Number(m[1]),BigInt(m[2])]);
  if(chunks.length!==150||chunks.some(([k],i)=>k!==i))throw Error("Unexpected chunks");
  const matrix=Array.from({length:9538},(_,i)=>{
    let w=chunks[Math.floor(i/64)][1] >> BigInt(36*(i%64));let a=0n,b=0n;
    for(let k=0;k<3;k++){const code=Number(w%4096n);w/=4096n;if(!code)continue;const bit=1n<<BigInt(Math.floor(code/2));if(code%2)b|=bit;else a|=bit}
    return [a,b];
  });
  const u=candidate.indexOf("def unitsAt (j : Nat)"), units=Array.from(candidate.slice(u,u+850).matchAll(/w\.testBit (\d+) then (\d+) else (\d+)/g),m=>[+m[1],+m[2],+m[3]]);
  if(units.length!==14||units.some(([j,p,n],i)=>j!==i||n!==p+1||p%2))throw Error("Unit code mismatch: "+units.length);
  const words=JSON.parse("["+candidate.match(/def validWords : Array Nat := #\[([0-9,\s]+)\]/)[1]+"]");
  const chains=snippet.match(/compactChainData : Array Nat := #\[([\s\S]*?)\]/)[1].match(/0x[0-9a-f]+/g).map(s=>{
    let w=BigInt(s);const len=Number(w%256n);w/=256n;return Array.from({length:len},()=>{const id=Number(w%16384n);w/=16384n;return id});
  });
  let table=BigInt(snippet.match(/compactCaseTable : Nat := (0x[0-9a-f]+)/)[1]),steps=0,maxSize=0;
  for(let i=0;i<101;i++) {
    const slot=Number(table%32768n);table/=32768n;const word=words[Math.floor(slot/32)];const ids=chains[slot%32];
    const db=matrix.concat(units.map(([j,p])=>{const bit=1n<<BigInt(p/2);return (word>>j)&1?[bit,0n]:[0n,bit]}));
    let [a,b]=db[ids[0]];
    for(const id of ids.slice(1)) {
      let [c,d]=db[id];const fwd=a&d,rev=c&b,pivot=fwd|rev;
      if(pivot===0n||(pivot&(pivot-1n))!==0n||(fwd!==0n&&rev!==0n))throw Error("Nonunique pivot at "+i+":"+id);
      if(fwd!==0n){a=(a^pivot)|c;b=b|(d^pivot)}
      else{a=(c^pivot)|a;b=d|(b^pivot)}
      maxSize=Math.max(maxSize,(a|b).toString(2).replaceAll("0","").length);steps++;
    }
    if(a!==0n||b!==0n)throw Error("Mask result is nonempty at "+i);
  }
  return {emptyResults:101,resolutions:steps,maxIntermediateWidth:maxSize};
}

const [unitPath, candidatePath, outputPath] = process.argv.slice(2);
if (!outputPath) throw Error('Expected input unit cases, exact candidate V6 and output Lean snippet');
const source = fs.readFileSync(unitPath, 'utf8');
const candidate = fs.readFileSync(candidatePath, 'utf8');
const digest = s => crypto.createHash('sha256').update(s).digest('hex');
const blob = s => crypto.createHash('sha1').update('blob '+Buffer.byteLength(s)+'\0').update(s).digest('hex');
if (blob(source) !== 'b789ff0104bad192789a51639589a419bcf8550c' || digest(candidate) !== 'aa31b6ff6c9c504b39757ba267abad09db128101d98ee9335c8dc39e52215222') throw Error('Input identity mismatch');
const snippet = buildCompact(source);
const checked = {...verifyCompact(snippet, source, candidate), ...replayPacked(snippet, source, candidate)};
const bytes = Buffer.byteLength(snippet), spare = 524288 - Buffer.byteLength(candidate);
fs.writeFileSync(outputPath, snippet);
console.log(JSON.stringify({...checked, bytes, stockCap:524288, stockV6:Buffer.byteLength(candidate), originalSpare:spare, leftBeforeIntegration:spare-bytes, gitBlob:blob(snippet), sha256:digest(snippet)}, null, 2));
