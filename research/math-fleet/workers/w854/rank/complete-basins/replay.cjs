"use strict";
// Strict-rank inversion and independent replay for the four previously accepted slopes.
function popcount(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function primeRanks(limit) {
  const odds = Math.floor((limit + 1) / 2);
  const composite = new Uint32Array(Math.ceil(odds / 32));
  const isComposite = i => (composite[i >>> 5] >>> (i & 31)) & 1;
  composite[0] = 1;
  for (let p = 3; p * p <= limit; p += 2) {
    if (isComposite((p - 1) / 2)) continue;
    for (let i = (p * p - 1) / 2; i < odds; i += p) composite[i >>> 5] |= 1 << (i & 31);
  }
  const width = 2048;
  const prefixes = new Uint32Array(Math.ceil(odds / width) + 1);
  let count = 0;
  for (let start = 0, b = 0; start < odds; start += width, b++) {
    prefixes[b] = count;
    const end = Math.min(odds, start + width);
    for (let i = start; i < end; i += 32) {
      const n = Math.min(32, end - i);
      const mask = n === 32 ? -1 : 2 ** n - 1;
      count += popcount(~composite[i >>> 5] & mask);
    }
  }
  prefixes[prefixes.length - 1] = count;
  function strict(x) {
    if (x <= 2) return 0;
    if (x > limit + 1) throw Error("Strict rank outside the sieve");
    const end = Math.floor(x / 2), b = Math.floor(end / width);
    let answer = 1 + prefixes[b], i = b * width;
    for (; i + 32 <= end; i += 32) answer += popcount(~composite[i >>> 5]);
    if (i < end) answer += popcount(~composite[i >>> 5] & (2 ** (end - i) - 1));
    return answer;
  }
  function nth(n) {
    if (n === 1) return 2;
    const ordinal = n - 1;
    if (ordinal < 1 || ordinal > count) throw Error("Prime index outside the sieve");
    let lo = 0, hi = prefixes.length - 1;
    while (hi - lo > 1) {
      const mid = Math.floor((lo + hi) / 2);
      if (prefixes[mid] < ordinal) lo = mid; else hi = mid;
    }
    let rank = prefixes[lo];
    for (let i = lo * width; i < odds; i++) {
      if (!isComposite(i) && ++rank === ordinal) return 2 * i + 1;
    }
    throw Error("Prime select exceeded its index block");
  }
  return {strict, nth};
}

function basin(targets) {
  const kBase = 1322164, offset = 20868473, cap = 1748116320732;
  const arg = (k, x) => Math.max(0, k * (x + kBase) - offset);
  const maxArg = Math.max(...targets.map(q => arg(q.k, q.terminal)));
  const pi = primeRanks(maxArg + 2);
  const step = (k, x) => Math.max(x, Math.min(cap, 1 + pi.strict(arg(k, x))));
  const answers = [];
  for (const {k, terminal, originalRows} of targets) {
    let x = 1;
    for (const row of originalRows) {
      if (row.a !== x || row.argument !== arg(k, x) || row.rank !== pi.strict(row.argument) || row.next !== step(k,x)) throw Error("Accepted rank replay differs");
      x = row.next;
    }
    if (x !== terminal || step(k, terminal) !== terminal) throw Error("Terminal mismatch");
    const rows = [];
    for (let b = terminal; b > 1; ) {
      const prime = pi.nth(b - 1);
      const a = Math.max(1, Math.min(b, Math.floor((prime + offset) / k) + 1 - kBase));
      const at = arg(k, a), below = a > 1 ? arg(k, a - 1) : null;
      if (a >= b || step(k, a) < b || (a > 1 && step(k, a - 1) >= b)) throw Error("Invalid inverse boundary");
      if (pi.strict(prime) !== b - 2 || pi.strict(prime + 1) !== b - 1) throw Error("Invalid indexed prime");
      rows.push({iterations: rows.length + 1, first_start: a, last_start: b - 1, cardinality: b - a,
                 last_threshold: b, one_based_prime_index: b - 1, prime,
                 argument: at, strict_rank: pi.strict(at),
                 below_argument: below, below_strict_rank: below === null ? null : pi.strict(below)});
      b = a;
    }
    if (rows.length !== originalRows.length || 1 + rows.reduce((n,r) => n + r.cardinality,0) !== terminal) throw Error("Basin coverage differs");
    const orbit = [1,...originalRows.map(r=>r.next)];
    for (let i = 0; i < rows.length; i++) {
      const split=rows[rows.length-i-1].last_start+1;
      if (!(orbit[i] < split && split <= orbit[i+1])) throw Error("Backward cut disagrees with forward bracket");
    }
    answers.push({slope:k, terminal, terminal_argument:arg(k,terminal), terminal_strict_rank:pi.strict(arg(k,terminal)), maximum_first_hitting_time:rows.length, starting_values:terminal,
      time_zero_starts:[terminal], rows});
  }
  return {problem:"OeisA247824.conjecture_2.R2.H2.R1.H1",convention:"inclusive start ranges, strict prime ranks, 1-based prime indexes",
          largest_terminal_argument:maxArg, complete_positive_starts:answers.reduce((n,a)=>n+a.starting_values,0), slopes:answers};
}

function independentReplay(inputs, result) {
  const queries = new Map();
  function add(x,r) {
    if (queries.has(x) && queries.get(x)!==r) throw Error("Inconsistent claimed rank at "+x);
    queries.set(x,r);
  }
  for(const q of inputs) for(const row of q.originalRows) add(row.argument,row.rank);
  let ranges=0,values=0;
  for(const s of result.slopes) {
    let last=s.terminal;
    add(s.terminal_argument,s.terminal_strict_rank);
    if(s.terminal_strict_rank!==s.terminal-1)throw Error("Terminal fixed-point rank differs");
    for(const row of s.rows) {
      if(row.last_threshold!==last || row.last_start!==last-1 || row.cardinality!==last-row.first_start) throw Error("Invalid adjacent bands");
      const n=row.first_start, k=s.slope, off=20868473, shift=1322164;
      if(Math.max(0,k*(n+shift)-off)!==row.argument || (n>1 && Math.max(0,k*(n-1+shift)-off)!==row.below_argument)) throw Error("Invalid argument");
      if(row.one_based_prime_index!==last-1 || row.strict_rank+1<last || (n>1&&row.below_strict_rank+1>=last)) throw Error("Invalid threshold");
      let lower=1,upper=last;
      while(lower<upper) {
        const m=Math.floor((lower+upper)/2);
        if(m>=last || row.prime<Math.max(0,k*(m+shift)-off)) upper=m;
        else lower=m+1;
      }
      if(lower!==n) throw Error("Binary-search inverse disagrees with the quotient formula");
      add(row.argument,row.strict_rank);if(n>1)add(row.below_argument,row.below_strict_rank);
      add(row.prime,last-2);add(row.prime+1,last-1);
      ranges++;last=n;
    }
    if(last!==1)throw Error("Gap in full basin");
    values+=s.terminal;
  }
  const list=[...queries].sort(([a],[b])=>a-b),limit=list.at(-1)[0];
  const root=Math.ceil(Math.sqrt(limit)),base=[],isComposite=new Uint8Array(root+1);
  for(let p=2; p<=root; p++) {
    if(isComposite[p])continue;
    base.push(p);
    for(let j=p*p;j<=root;j+=p)isComposite[j]=1;
  }
  let q=0,count=1;
  while(q<list.length&&list[q][0]<=2) {if(list[q++][1]!==0)throw Error("Unexpected rank at small input");}
  const width=262144;
  for(let lo=3;lo<=limit+1;lo+=2*width) {
    const length=Math.min(width,Math.floor((limit+1-lo)/2)+1);
    if(length<=0)break;
    const mark=new Uint8Array(length),hi=lo+2*(length-1);
    for(const p of base) {
      if(p===2)continue;
      if(p*p>hi)break;
      let first=Math.max(p*p,Math.ceil(lo/p)*p);
      if(first%2===0)first+=p;
      for(let i=(first-lo)/2;i<length;i+=p)mark[i]=1;
    }
    let i=0;
    while(q<list.length&&list[q][0]<=hi+2) {
      const [x,expected]=list[q++];
      for(;i<length&&lo+2*i<x;i++)count+=1-mark[i];
      if(count!==expected)throw Error("Independent segmented sieve mismatch at "+x+" expected "+expected+" got "+count);
    }
    for(;i<length;i++)count+=1-mark[i];
  }
  if(q!==list.length)throw Error("Some rank points were not independently observed");
  return {independent_prime_rank_queries:list.length,maximum_query:limit,original_four_trajectory_rows:inputs.reduce((a,b)=>a+b.originalRows.length,0),
          disjoint_nonterminal_hitting_time_ranges:ranges,terminal_singletons:result.slopes.length,positive_initial_values:values,
          methods:["Independent segmented Eratosthenes with byte marks and sorted strict-rank requests","Binary search of each inverse against the literal indexed prime"],
          exact_ranks_all_equal:true};
}

function basinLeanArtifacts(data, stock) {
  const pivot = 119013376, size=262144;
  const [first,second] = stock.split("namespace W854.LastRank19");
  const boundaries=[first,second].map(src=>new Map([...src.matchAll(/theorem boundary(\d+) : Fc (?:15430|24299) (\d+) = (\d+) :=/g)].map(m=>[Number(m[1]),[Number(m[2]),Number(m[3])]])));
  if(boundaries[0].size!==455||boundaries[1].size!==673)throw Error("Original boundary inventory differs");
  const requests = new Map();
  for(const slope of data.slopes){
    const add=(x,n)=>{if(requests.has(x)&&requests.get(x)!==n)throw Error("Conflicting rank");requests.set(x,n)};
    add(slope.terminal_argument,slope.terminal_strict_rank);
    for(const row of slope.rows){add(row.argument,row.strict_rank);if(row.below_argument!==null)add(row.below_argument,row.below_strict_rank)}
  }
  const groups = new Map();
  for(const [x,n] of [...requests].sort(([u],[v])=>u-v)){
    const odd=Math.floor(x/2), band=odd>=pivot?1:0, startBase=band?pivot:0;
    const b=Math.floor((odd-startBase)/size), start=startBase+b*size, t=odd-start, f=n-(band?2700:1802)+1;
    if(boundaries[band].get(b)?.[0]!==start)throw Error("Original base missing");
    const key=band+"_"+b;
    if(!groups.has(key))groups.set(key,{key,b,band,start,base:boundaries[band].get(b)[1],src:band?"W854.LastRank19":"W854.SingleRank18",rows:[]});
    groups.get(key).rows.push({x,n,t,f});
  }
  const header="import W854Original19\n\n/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.\nThe segmented sieve and popcount are due to @tushargupta-hy. -/\n\nnamespace W854.BasinRanks\n";
  const options="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n";
  const modules=[], splitGroups=[], all=[...groups.values()];
  for(let offset=0;offset<all.length;offset+=24){
    const part=all.slice(offset,offset+24);let body=header;
    for(const g of part){
      const unique=[...new Map(g.rows.map(r=>[r.t,r])).values()];
      const pairs=unique.map(r=>"("+r.t+","+r.f+")").join(",");
      body+="\n"+options+"private def offsets"+g.key+" : List (ℕ × ℕ) := ["+pairs+"]\n";
      body+="\n"+options+"private noncomputable def checked"+g.key+" : PLift ("+g.src+".Checked "+g.start+" "+g.base+" offsets"+g.key+") := ⟨by decide +kernel⟩\n";
      for(const r of g.rows){
        body+="\n"+options+"theorem q"+r.x+" : Nat.primeCounting' "+r.x+" = "+r.n+" :=\n  "+g.src+".point "+r.t+" "+r.f+" "+g.src+".boundary"+g.b+" checked"+g.key+".down\n";
      }
    }
    body+="\nend W854.BasinRanks\n\n#print axioms W854.BasinRanks.q"+part.at(-1).rows.at(-1).x+"\n";
    const name="BasinRanks"+(modules.length+1);modules.push([name,body]);splitGroups.push({module:name,blocks:part.length,rank_equalities:part.reduce((n,q)=>n+q.rows.length,0)});
  }
  let application=modules.map(([name])=>"import "+name).join("\n")+"\nimport Basin\n\nnamespace W854.CompleteBasins\nopen W854.Basin W854.ExactTerminal W854.BasinRanks\n";
  for(const q of data.slopes) {
    const k=q.slope,T=q.terminal,m=q.rows.length;
    application+="\n"+options+"def cuts"+k+" : List ℕ := ["+q.rows.map(v=>v.first_start).join(",")+"]\n";
    application+="\n"+options+"theorem fixed"+k+" : step "+k+" "+T+" = "+T+" := by\n  change max "+T+" (min 1748116320732 (Nat.primeCounting' "+q.terminal_argument+" + 1)) = "+T+"\n  rw [q"+q.terminal_argument+"]\n  decide\n";
    application+="\n"+options+"theorem checked"+k+" : Checked "+k+" "+T+" cuts"+k+" := by\n  unfold cuts"+k+"\n";
    for(const row of q.rows) {
      const before=row.below_argument===null?"(Or.inl rfl)":"(Or.inr q"+row.below_argument+")";
      application+="  refine ⟨boundary_from_ranks "+k+" "+row.first_start+" "+row.last_threshold+" "+row.strict_rank+" "+(row.below_strict_rank??0)+" q"+row.argument+" "+before+", ?_⟩\n";
    }
    application+="  trivial\n";
    application+="\n"+options+"theorem classification"+k+" {x n : ℕ} (positive : 0 < x) (upper : x ≤ "+T+") (size : n ≤ "+m+") :\n    (step "+k+")^[n] x = "+T+" ↔ cut "+T+" cuts"+k+" n ≤ x :=\n  hits_iff fixed"+k+" cuts"+k+" checked"+k+" n (show n ≤ "+m+" from size) positive upper\n";
    application+="\n"+options+"theorem first"+k+" {x n : ℕ} (positive : 0 < x) (upper : x ≤ "+T+") (size : n + 1 ≤ "+m+")\n    (entered : cut "+T+" cuts"+k+" (n+1) ≤ x) (outside : x < cut "+T+" cuts"+k+" n) :\n    IsLeast {j : ℕ | (step "+k+")^[j] x = "+T+"} (n+1) :=\n  first_in_range fixed"+k+" cuts"+k+" checked"+k+" n (show n+1 ≤ "+m+" from size) positive upper entered outside\n";
  }
  application+="\nend W854.CompleteBasins\n\n"+data.slopes.flatMap(q=>["classification","first"].map(k=>"#print axioms W854.CompleteBasins."+k+q.slope)).join("\n")+"\n";
  return {modules,application,splitGroups,rank_requests:requests.size,occupied_blocks:groups.size};
}

const fs = require("node:fs");
const path = require("node:path");
const folder = __dirname;
const read = file => fs.readFileSync(path.join(folder,file),"utf8");
const early = JSON.parse(read("../16-17.json"));
const late = JSON.parse(read("../18-19.json"));
const inputs = [...early.targets.map(q => ({k:q.k, terminal:q.target, originalRows:q.rows})),
  ...[18,19].map(k => ({k,terminal:late.targets[k],originalRows:late.rows[k]}))];
const original = read("../two-slope-split/proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H1.lean");
const expected = "ebf43d85953f823bcc25cb82468ba952ea2df99e15d9394bd55659f220cfdbec";
if (require("node:crypto").createHash("sha256").update(original).digest("hex") !== expected) throw Error("Original stock source differs");
const output = basin(inputs);
const replay = independentReplay(inputs,output);
const formal = basinLeanArtifacts(output,original);
const emitted = [["all-starts.json",JSON.stringify(output)+"\n"],["independent-ranks.json",JSON.stringify(replay,null,2)+"\n"],
  ...formal.modules.map(([name,src])=>[name+".lean",src]),["RegisteredBasins.lean",formal.application]];
for(const [name,src] of emitted){
  if(process.argv.includes("--write")) fs.writeFileSync(path.join(folder,name),src);
  else if(read(name)!==src)throw Error("Checked-in result differs: "+name);
}
console.log(JSON.stringify({...replay,emitted:emitted.length,occupied_blocks:formal.occupied_blocks,kernel_ranks:formal.rank_requests}));
