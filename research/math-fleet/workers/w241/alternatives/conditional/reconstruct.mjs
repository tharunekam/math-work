import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

function decodeH2Source(source) {
  const arrays = new Map();
  for (const match of source.matchAll(/^def (\w+) : Array Nat := #\[(.*)\]$/gm)) {
    arrays.set(match[1], match[2].split(",").filter(value => value.trim()).map(value => BigInt(value)));
  }
  function makeReader(prefix) {
    const line = source.split("\n").find(value => value.startsWith("def " + prefix + "Read "));
    const found = line?.match(/:= \(\((.*)\)\)\.getD \(i % (\d+)\) 0$/);
    if (!found) throw Error("unsupported exact reader " + prefix);
    const tokens = found[1].match(/\(|\)|if|then|else|i|<|\d+|[A-Za-z]+\d+/g);
    if (tokens.join("") !== found[1].replace(/\s+/g, "")) throw Error("unrecognized reader syntax");
    let at = 0;
    const consume = expected => { if (tokens[at++] !== expected) throw Error("reader syntax differs"); };
    function expression() {
      if (tokens[at] === "(") {
        at++;
        const value = expression();
        consume(")");
        return value;
      }
      if (tokens[at] === "if") {
        at++;
        consume("i"); consume("<");
        const threshold = Number(tokens[at++]);
        consume("then");
        const left = expression();
        consume("else");
        const right = expression();
        return {threshold, left, right};
      }
      const name = tokens[at++];
      if (!arrays.has(name)) throw Error("missing reader table " + name);
      return {name};
    }
    const root = expression();
    if (at !== tokens.length) throw Error("trailing reader expression");
    const block = Number(found[2]);
    return index => {
      let node = root;
      while (!node.name) node = index < node.threshold ? node.left : node.right;
      return arrays.get(node.name)[index % block] ?? 0n;
    };
  }
  function makeDecoder(prefix) {
    const start = source.indexOf("def " + prefix + "Decode ");
    const body = source.slice(start, source.indexOf("\ndef ", start + 1));
    const first = body.match(/p >>> \((\d+) \* \(\(x >>> 1\) % (\d+)\)\)/);
    const second = body.match(/q >>> \((\d+) \* \(\(x >>> 2\) % (\d+)\)\)/);
    const shifts = [...body.matchAll(/p q n \(x >>> (\d+)\)/g)].map(row => BigInt(row[1]));
    const line = source.split("\n").find(value => value.startsWith("def " + prefix + "List "));
    const config = line?.match(/getD \(i \/ (\d+)\) 0\) \(\w+\.getD \(i \/ (\d+)\) 0\) (\d+) \(/);
    if (!first || !second || shifts.length !== 3 || !config || first[1] !== second[1] || config[1] !== config[2]) {
      throw Error("unsupported decoder " + prefix);
    }
    const width = BigInt(first[1]), modulus = 1n << width;
    const countA = BigInt(first[2]), countB = BigInt(second[2]);
    const block = Number(config[1]), fuel = Number(config[3]);
    const read = makeReader(prefix);
    return index => {
      const poolA = arrays.get(prefix + "A")[Math.floor(index / block)] ?? 0n;
      const poolB = arrays.get(prefix + "B")[Math.floor(index / block)] ?? 0n;
      let value = read(index);
      const result = [];
      for (let step = 0; step < fuel && value > 1n; step++) {
        if ((value & 1n) === 0n) {
          result.push(Number((poolA >> (width * ((value >> 1n) % countA))) % modulus));
          value >>= shifts[0];
        } else if ((value & 3n) === 1n) {
          result.push(Number((poolB >> (width * ((value >> 2n) % countB))) % modulus));
          value >>= shifts[1];
        } else {
          result.push(Number((value >> 2n) % modulus));
          value >>= shifts[2];
        }
      }
      if (value > 1n) throw Error("finite decoder fuel exhausted");
      return result;
    };
  }
  const physical = arrays.get("physical").map(Number);
  if (new Set(physical).size !== physical.length || physical.some(value => value >= 7168)) {
    throw Error("physical variable map differs");
  }
  const literalCount = [...arrays].filter(([name]) => /^lit\d+$/.test(name)).reduce((sum,[,values]) => sum + values.length,0);
  const reasonCount = [...arrays].filter(([name]) => /^reason\d+$/.test(name)).reduce((sum,[,values]) => sum + values.length,0);
  const base = Number(source.match(/def hints \(i : Nat\) := reasonList \(i - (\d+)\)/)?.[1]);
  if (base + reasonCount !== literalCount) throw Error("clause and reason counts differ");
  const decodeLiteral = makeDecoder("lit"), decodeReason = makeDecoder("reason");
  const clauses = Array.from({length:literalCount},(_,i)=>decodeLiteral(i));
  const reasons = Array.from({length:reasonCount},(_,i)=>decodeReason(i));
  if (clauses.at(-1).length !== 0) throw Error("missing final empty clause");
  for (const clause of clauses) for (const literal of clause) {
    if (Math.floor(literal / 2) >= physical.length) throw Error("literal outside actual physical map");
  }
  return {base, physical, clauses, reasons};
}

function exactRupReplay(database, clause, hints, bound) {
  const marked = new Set(clause);
  const used = [];
  const propagated = [];
  for (const index of hints) {
    if (!Number.isSafeInteger(index) || index < 0 || index >= bound) throw Error("forward clause hint");
    used.push(index);
    const remaining = database[index].filter(literal => !marked.has(literal));
    if (remaining.length === 0) return {used, propagated};
    if (remaining.length !== 1) throw Error("nonunit RUP hint " + index);
    marked.add(remaining[0] ^ 1);
    propagated.push(remaining[0]);
  }
  throw Error("RUP refutation ended without conflict");
}

function combineConditionalH2(cases, replay) {
  const firstAtom = 13 * 256 + 14 * 16 + 15;
  const secondAtom = 1 * 256 + 2 * 16 + 3;
  const keyOf = clause => [...new Set(clause)].sort((a,b) => a-b).join(",");
  const proofCases = [];
  const summary = [];
  for (let index=0; index<cases.length; index++) {
    const original = cases[index];
    const canonical = original.clauses.map(clause => clause.map(literal =>
      2 * original.physical[Math.floor(literal/2)] + literal%2));
    const assumptions = [2*firstAtom + Number(index>=2), 2*secondAtom + index%2];
    const dependency = new Uint8Array(original.clauses.length);
    const assumptionRows = [];
    for (let row=0; row<original.base; row++) {
      if (canonical[row].length === 1) {
        const position = assumptions.indexOf(canonical[row][0]);
        if (position >= 0) { dependency[row] = 1 << position; assumptionRows.push(row); }
      }
    }
    const lifted = canonical.slice(0,original.base);
    const usedHints = [];
    const counts = [0,0,0,0];
    let tautologies=0;
    for(let row=original.base;row<canonical.length;row++) {
      const checked = replay(original.clauses,original.clauses[row],original.reasons[row-original.base],row);
      for (const hint of checked.used) dependency[row] |= dependency[hint];
      counts[dependency[row]]++;
      const additions = assumptions.filter((_,bit) => dependency[row] & (1 << bit)).map(literal => literal ^ 1);
      const clause = [...new Set([...canonical[row],...additions])].sort((a,b)=>a-b);
      lifted.push(clause);
      usedHints.push(checked.used);
      if(clause.some(literal=>clause.includes(literal^1)))tautologies++;
    }
    proofCases.push({original,canonical,dependency:Array.from(dependency),assumptions,assumptionRows,lifted,usedHints});
    summary.push({case:index+1,assumption_rows:assumptionRows.length,dependency_masks:counts,tautological_lifted_clauses:tautologies});
  }
  const database = [], origins=[], byKey=new Map();
  function initial(clause,origin) {
    const key=keyOf(clause);
    if(byKey.has(key))return byKey.get(key);
    const index=database.length;
    database.push(clause);origins.push(origin);byKey.set(key,index);
    return index;
  }
  for(let caseIndex=0;caseIndex<proofCases.length;caseIndex++){
    const item=proofCases[caseIndex];
    for(let row=0;row<item.original.base;row++){
      if(item.dependency[row]===0)initial(item.canonical[row],{kind:"source",case:caseIndex+1,row});
    }
  }
  const ordinarySources=database.length;
  for(let caseIndex=0;caseIndex<proofCases.length;caseIndex++){
    const item=proofCases[caseIndex];
    for(let row=item.original.base;row<item.lifted.length;row++){
      const clause=item.lifted[row];
      if(clause.some(literal=>clause.includes(literal^1))){
        initial(clause,{kind:"tautology",case:caseIndex+1,row});
      }
    }
  }
  const base=database.length,reasons=[],finals=[];
  let duplicates=0,deletedAssumptionHints=0,trimmedHints=0;
  function derive(clause,hints,origin) {
    const key=keyOf(clause);
    if(byKey.has(key)){duplicates++;return byKey.get(key);}
    const checked=replay(database,clause,hints,database.length);
    trimmedHints+=hints.length-checked.used.length;
    const index=database.length;
    database.push(clause);reasons.push(checked.used);origins.push(origin);byKey.set(key,index);
    return index;
  }
  for(let caseIndex=0;caseIndex<proofCases.length;caseIndex++){
    const item=proofCases[caseIndex],mapping=[];
    for(let row=0;row<item.original.base;row++){
      mapping[row]=item.dependency[row]===0?byKey.get(keyOf(item.canonical[row])):null;
    }
    for(let row=item.original.base;row<item.lifted.length;row++){
      const mapped=[];
      for(const hint of item.usedHints[row-item.original.base]){
        const target=mapping[hint];
        if(target===null){deletedAssumptionHints++;continue;}
        if(target===undefined)throw Error("missing conditional premise");
        mapped.push(target);
      }
      mapping[row]=derive(item.lifted[row],mapped,{kind:"derived",case:caseIndex+1,row});
    }
    finals.push(mapping.at(-1));
  }
  const first=derive([2*firstAtom+1],[finals[0],finals[1]],{kind:"combine_false_first"});
  const second=derive([2*firstAtom],[finals[2],finals[3]],{kind:"combine_true_first"});
  const end=derive([],[first,second],{kind:"final"});
  if(end!==database.length-1||database[end].length!==0)throw Error("missing combined contradiction");
  for(let row=base;row<database.length;row++) replay(database,database[row],reasons[row-base],row);
  return {
    base,ordinarySources,tautologySources:base-ordinarySources,database,reasons,origins,
    summary:{
      cases:summary,ordinary_source_clauses:ordinarySources,tautology_source_clauses:base-ordinarySources,
      unique_derived_clauses:reasons.length,shared_clauses_reused:duplicates,
      deleted_assumption_hints:deletedAssumptionHints,unused_hint_suffixes_removed:trimmedHints,
      derived_literals:database.slice(base).reduce((sum,row)=>sum+row.length,0),
      derived_hints:reasons.reduce((sum,row)=>sum+row.length,0),
      all_conditional_rows_independently_replayed:true,final_empty_clause:end,
      formal_status:"Unformalized alternative proof reconstruction"
    }
  };
}

function pruneRupHints(database, clause, hints, bound) {
  const causes = new Map(clause.map(literal => [literal, -1]));
  const steps = [];
  let conflict = -1;
  for (const index of hints) {
    if (!Number.isSafeInteger(index) || index < 0 || index >= bound) {
      throw Error("forward clause hint");
    }
    const premise = database[index];
    const residual = premise.filter(literal => !causes.has(literal));
    const dependencies = [...new Set(premise.filter(literal => causes.has(literal)).map(literal => causes.get(literal)))];
    if (residual.length > 1) throw Error("nonunit original RUP hint");
    const step = steps.length;
    steps.push({index, dependencies});
    if (residual.length === 0) {
      conflict = step;
      break;
    }
    const falsified = residual[0] ^ 1;
    if (!causes.has(falsified)) causes.set(falsified, step);
  }
  if (conflict < 0) throw Error("missing original RUP conflict");
  const needed = new Set([conflict]);
  const pending = [conflict];
  while (pending.length) {
    const current = pending.pop();
    for (const dependency of steps[current].dependencies) {
      if (dependency >= 0 && !needed.has(dependency)) {
        needed.add(dependency);
        pending.push(dependency);
      }
    }
  }
  return steps.filter((_, index) => needed.has(index)).map(step => step.index);
}

function compactRupPacket(packet, pruneHints, replayHints) {
  const reasons=packet.reasons.map((hints,offset)=>{
    const row=packet.base+offset;
    const pruned=pruneHints(packet.database,packet.database[row],hints,row);
    replayHints(packet.database,packet.database[row],pruned,row);
    return pruned;
  });
  const needed=new Set([packet.database.length-1]);
  const pending=[packet.database.length-1];
  while(pending.length) {
    const row=pending.pop();
    if(row<packet.base)continue;
    for(const hint of reasons[row-packet.base])if(!needed.has(hint)){needed.add(hint);pending.push(hint);}
  }
  const indices=[...needed].sort((a,b)=>a-b);
  const remap=new Map(indices.map((row,index)=>[row,index]));
  const database=indices.map(row=>packet.database[row]);
  const origins=indices.map(row=>packet.origins[row]);
  const base=indices.filter(row=>row<packet.base).length;
  const compactReasons=indices.filter(row=>row>=packet.base).map(row=>reasons[row-packet.base].map(hint=>remap.get(hint)));
  for(let row=base;row<database.length;row++)replayHints(database,database[row],compactReasons[row-base],row);
  return {base,database,reasons:compactReasons,origins,summary:{
    source_rows:base,derived_rows:database.length-base,
    derived_literals:database.slice(base).reduce((sum,row)=>sum+row.length,0),
    hints:compactReasons.reduce((sum,row)=>sum+row.length,0),
    unreachable_rows_removed:packet.database.length-database.length,
    final_empty_clause:database.length-1,
    all_rows_replayed:true,formal_status:"Unformalized alternative proof reconstruction"
  }};
}

function explainRup(database,clause,hints,bound){
  const causes=new Map(clause.map(literal=>[literal,-1]));
  const steps=[];
  let conflict=-1;
  for(const index of hints){
    if(!Number.isSafeInteger(index)||index<0||index>=bound)throw Error("forward RUP hint");
    const premise=database[index];
    const residual=premise.filter(literal=>!causes.has(literal));
    if(residual.length>1)throw Error("nonunit RUP hint");
    const dependencies=premise.filter(literal=>causes.has(literal)).map(literal=>({literal,cause:causes.get(literal)}));
    const current=steps.length;
    steps.push({index,dependencies});
    if(!residual.length){conflict=current;break;}
    const falsified=residual[0]^1;
    if(!causes.has(falsified))causes.set(falsified,current);
  }
  if(conflict<0)throw Error("missing RUP conflict");
  const needed=new Set([conflict]),pending=[conflict],hypotheses=new Set();
  while(pending.length){
    const current=pending.pop();
    for(const dependency of steps[current].dependencies){
      if(dependency.cause<0)hypotheses.add(dependency.literal);
      else if(!needed.has(dependency.cause)){needed.add(dependency.cause);pending.push(dependency.cause);}
    }
  }
  return {
    clause:clause.filter(literal=>hypotheses.has(literal)),
    hints:steps.filter((_,index)=>needed.has(index)).map(step=>step.index)
  };
}

function subsumeRupPacket(packet,explain,replay){
  const database=[],origins=[],reasons=[],mapping=[],buckets=new Map();
  let base=0,subsumedSources=0,subsumedDerived=0,strengthened=0,removedLiterals=0;
  function subsetIndex(clause){
    const available=new Set(clause);
    for(const literal of clause){
      for(const index of buckets.get(literal)??[]){
        const candidate=database[index];
        if(candidate.length<=clause.length&&candidate.every(value=>available.has(value)))return index;
      }
    }
    return undefined;
  }
  function append(clause,origin){
    const index=database.length;
    database.push(clause);origins.push(origin);
    if(clause.length){const bucket=buckets.get(clause[0])??[];bucket.push(index);buckets.set(clause[0],bucket);}
    return index;
  }
  const sources=Array.from({length:packet.base},(_,row)=>row).sort((a,b)=>packet.database[a].length-packet.database[b].length||a-b);
  for(const row of sources){
    const clause=[...new Set(packet.database[row])].sort((a,b)=>a-b);
    const existing=subsetIndex(clause);
    if(existing!==undefined){mapping[row]=existing;subsumedSources++;}
    else mapping[row]=append(clause,packet.origins[row]);
  }
  base=database.length;
  for(let row=packet.base;row<packet.database.length;row++){
    const clause=[...new Set(packet.database[row])].sort((a,b)=>a-b);
    const existing=subsetIndex(clause);
    if(existing!==undefined){mapping[row]=existing;subsumedDerived++;continue;}
    const hints=packet.reasons[row-packet.base].map(hint=>mapping[hint]);
    const improved=explain(database,clause,hints,database.length);
    replay(database,improved.clause,improved.hints,database.length);
    if(improved.clause.length<clause.length){strengthened++;removedLiterals+=clause.length-improved.clause.length;}
    const after=subsetIndex(improved.clause);
    if(after!==undefined){mapping[row]=after;subsumedDerived++;continue;}
    mapping[row]=append(improved.clause,packet.origins[row]);
    reasons.push(improved.hints);
  }
  if(database.at(-1).length)throw Error("missing subsumed final empty clause");
  for(let row=base;row<database.length;row++)replay(database,database[row],reasons[row-base],row);
  return {base,database,reasons,origins,summary:{
    source_rows:base,derived_rows:reasons.length,subsumed_source_rows:subsumedSources,subsumed_derived_rows:subsumedDerived,
    strengthened_derived_clauses:strengthened,removed_literals:removedLiterals,
    derived_literals:database.slice(base).reduce((sum,row)=>sum+row.length,0),hints:reasons.reduce((sum,row)=>sum+row.length,0),
    all_rows_replayed:true,formal_status:"Unformalized alternative proof reconstruction"
  }};
}

function checkGeometricSources(packet) {
  const allowed=new Map();
  const key=clause=>[...new Set(clause)].sort((a,b)=>a-b).join(",");
  const color=(a,b,c,bit)=>2*(a*256+b*16+c)+Number(bit);
  const auxiliary=(tag,a,b,bit)=>2*(4096+tag*256+a*16+b)+Number(bit);
  function add(kind,clause) { allowed.set(key(clause),kind); }
  function combinations(size, visit, prefix=[],start=0) {
    if(prefix.length===size){visit(prefix);return;}
    for(let value=start;value<16-(size-prefix.length)+1;value++){
      combinations(size,visit,[...prefix,value],value+1);
    }
  }
  combinations(2,([a,b])=>{
    add("joined44",[auxiliary(3,a,b,false),auxiliary(2,a,b,false)]);
    add("joined35",[auxiliary(1,a,b,false),auxiliary(4,a,b,false)]);
  });
  combinations(3,([a,b,c])=>{
    add("end3True",[color(a,b,c,false),auxiliary(1,a,c,true)]);
  });
  combinations(4,([a,b,c,d])=>{
    const triples=[[a,b,c],[a,b,d],[a,c,d],[b,c,d]];
    for(const slots of [[0,1,2],[0,1,3],[0,2,3],[1,2,3]]){
      for(const bit of [false,true]){
        add("packet",slots.map((slot,index)=>color(...triples[slot],index===1?bit:!bit)));
      }
    }
    add("end4True",[color(a,b,c,false),color(b,c,d,false),auxiliary(3,a,d,true)]);
    add("end4False",[color(a,b,c,true),color(b,c,d,true),auxiliary(2,a,d,true)]);
  });
  combinations(5,([a,b,c,d,e])=>{
    add("noTrue5",[color(a,b,c,false),color(b,c,d,false),color(c,d,e,false)]);
    add("end5False",[color(a,b,c,true),color(b,c,d,true),color(c,d,e,true),auxiliary(4,a,e,true)]);
  });
  combinations(6,([a,b,c,d,e,f])=>{
    add("noFalse6",[color(a,b,c,true),color(b,c,d,true),color(c,d,e,true),color(d,e,f,true)]);
  });
  for(const [a,b,c,bit] of [[6,7,8,true],[7,8,9,false],[6,7,9,true],[6,8,9,true],[3,4,5,false],[10,11,12,true],[7,9,10,false]]){
    add("common_unit",[color(a,b,c,bit)]);
  }
  const counts={};
  for(let row=0;row<packet.base;row++){
    const kind=allowed.get(key(packet.database[row]));
    if(!kind)throw Error("source outside the common geometric rule family at "+row);
    counts[kind]=(counts[kind]??0)+1;
  }
  return {allowed_rules:allowed.size,verified_source_rows:packet.base,rule_counts:counts,
    discharged_assumptions:["g 13 14 15","g 1 2 3"],
    semantic_status:"Numeric correspondence to the rule families proved in the four original Lean sources"};
}

function pooledEncodingCost(rows,width) {
  let best;
  for(const block of [64,128,256,512,1024]) {
    const frequencies=[];
    for(let start=0;start<rows.length;start+=block){
      const count=new Map();
      for(const row of rows.slice(start,start+block))for(const value of row)count.set(value,(count.get(value)||0)+1);
      frequencies.push([...count.entries()].sort((a,b)=>b[1]-a[1]||a[0]-b[0]));
    }
    for(const sizeA of [8,16,32,64,128])for(const sizeB of [16,32,64,128,256,512]){
      let bits=rows.length;
      const costA=1+Math.log2(sizeA),costB=2+Math.log2(sizeB),raw=2+width;
      for(const items of frequencies){
        const countA=Math.min(sizeA,items.length),countB=Math.min(sizeB,items.length-countA);
        bits+=(countA+countB)*width;
        for(let index=0;index<items.length;index++){
          const cost=index<countA?costA:index<countA+countB?costB:raw;
          bits+=items[index][1]*cost;
        }
      }
      const candidate={block,sizeA,sizeB,bits,packed_bytes:Math.ceil(bits/8),hex_digits:Math.ceil(bits/4),base85_chars:Math.ceil(bits/Math.log2(85))};
      if(!best||bits<best.bits)best=candidate;
    }
  }
  return best;
}

const expected = [
  "f18785b40227179c83d89e415e21a53ba03d8fb745d1a759f8f7437074cbc487",
  "2c3a000a59b9449e1976af91aa4730b75a828e1d9ed4bb00da5bf39b54975f22",
  "be51e04fdb4b627a0e860688ce9f24b45fdd66e5de47519b8b0eeb816538204b",
  "494cf5b78914844d63f8d9c5848db1d08b7ba49cb84ce79d9d31901f14cd1991"
];

function digest(value) {
  return createHash("sha256").update(value).digest("hex");
}

function packetDigest(packet) {
  return digest(JSON.stringify({
    base: packet.base,
    database: packet.database,
    reasons: packet.reasons
  }) + "\n");
}

const paths = process.argv.slice(2);
if (paths.length !== 4) {
  throw Error("usage: node reconstruct.mjs H1.lean H2.lean H3.lean H4.lean");
}
const input = paths.map((path, index) => {
  const bytes = readFileSync(path);
  const sha256 = digest(bytes);
  if (sha256 !== expected[index]) throw Error("unexpected original source at case " + (index + 1));
  const decoded = decodeH2Source(bytes.toString("utf8"));
  for (let row = decoded.base; row < decoded.clauses.length; row++) {
    exactRupReplay(decoded.clauses, decoded.clauses[row], decoded.reasons[row - decoded.base], row);
  }
  return {decoded, metadata: {
    case: index + 1,
    source_bytes: bytes.length,
    sha256,
    variables: decoded.physical.length,
    source_clauses: decoded.base,
    derived_clauses: decoded.reasons.length,
    hints: decoded.reasons.reduce((sum, row) => sum + row.length, 0)
  }};
});
const combined = combineConditionalH2(input.map(row => row.decoded), exactRupReplay);
const compact = compactRupPacket(combined, pruneRupHints, exactRupReplay);
const subsumed = subsumeRupPacket(compact, explainRup, exactRupReplay);
const final = compactRupPacket(subsumed, pruneRupHints, exactRupReplay);
const semantic = checkGeometricSources(final);
const physical = [...new Set(final.database.flat().map(literal => Math.floor(literal / 2)))].sort((a, b) => a - b);
const remap = new Map(physical.map((value, index) => [value, index]));
const literals = final.database.map(row => row.map(literal => 2 * remap.get(Math.floor(literal / 2)) + literal % 2));
const literalWidth = Math.ceil(Math.log2(2 * physical.length));
const hintWidth = Math.ceil(Math.log2(final.database.length));
const literalCost = pooledEncodingCost(literals, literalWidth);
const hintCost = pooledEncodingCost(final.reasons, hintWidth);
const receipt = {
  scope: "Discharge the two Boolean split assumptions in the four original W241 certificates",
  formal_status: "Unformalized alternative proof reconstruction",
  upstream_stock_checker: false,
  root_problem_proved: false,
  input: input.map(row => row.metadata),
  combined: {...combined.summary, packet_sha256: packetDigest(combined)},
  compact: {...compact.summary, packet_sha256: packetDigest(compact)},
  subsumption: subsumed.summary,
  final: {...final.summary, packet_sha256: packetDigest(final)},
  common_geometric_sources: semantic,
  local_pool_measurement: {
    variables: physical.length,
    literal_width: literalWidth,
    hint_width: hintWidth,
    literals: literalCost,
    hints: hintCost,
    optimistic_total_packed_bytes: literalCost.packed_bytes + hintCost.packed_bytes,
    optimistic_total_base85_characters: literalCost.base85_chars + hintCost.base85_chars,
    excludes: "Reader code, source semantics, physical map, row boundaries, theorem declarations and source formatting",
    interpretation: "Minimum over the explicitly enumerated local-pool parameter grid only"
  }
};
process.stdout.write(JSON.stringify(receipt, null, 2) + "\n");
