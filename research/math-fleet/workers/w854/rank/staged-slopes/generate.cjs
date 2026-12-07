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


function combinedStock(original, stages) {
  const width=262144, pivot=119013376, options="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n";
  const loStart=original.indexOf("namespace W854.SingleRank18");
  const loEnd=original.indexOf("end W854.SingleRank18",loStart);
  const hiStart=original.indexOf("namespace W854.LastRank19",loEnd);
  const hiEnd=original.indexOf("end W854.LastRank19",hiStart);
  if([loStart,loEnd,hiStart,hiEnd].some(x=>x<0))throw Error("Original names differ");
  const halves=[{name:"SingleRank18",body:original.slice(loStart,loEnd),origin:0,cut:15430,primeCount:1802,size:454},
    {name:"LastRank19",body:original.slice(hiStart,hiEnd),origin:pivot,cut:24299,primeCount:2700,size:672}];
  const counts=halves.map(h=>{
    const re=new RegExp("theorem boundary(\\d+) : Fc "+h.cut+" (\\d+) = (\\d+) :=","g");
    const result=Array.from(h.body.matchAll(re),m=>({i:+m[1],start:+m[2],value:+m[3]}));
    if(result.length!==h.size+1||result.some((v,i)=>v.i!==i||v.start!==h.origin+i*width))throw Error("Missing exact boundary");
    return result;
  });
  const groups=halves.map(h=>Array.from({length:h.size},()=>[]));
  const facts=stages.map(()=>[]);
  const stageHalves=stages.map(()=>new Set());
  for(const [stage,s] of stages.entries())for(const [i,r] of s.originalRows.entries()){
    const half=Math.floor(r.argument/2), side=half<=pivot?0:1, h=halves[side];
    const block=Math.floor((half-h.origin-1)/width), offset=half-h.origin-block*width;
    if(block<0||block>=h.size||offset<1||offset>width||r.argument-1>=h.cut*h.cut||r.argument<h.cut)throw Error("Point outside stock proof");
    const f=r.rank-h.primeCount+1, value="rank"+s.k+"_"+(i+1);
    groups[side][block].push({offset,f,argument:r.argument,rank:r.rank,name:value});
    facts[stage].push("lowerRank "+r.argument+" "+r.rank+" "+offset+" "+f+" boundary"+block+" block"+block+".down");
    stageHalves[stage].add(side);
  }
  let out=original.slice(0,loStart);
  const oldImport="import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1";
  const newImport="import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1";
  if(out.split(oldImport).length!==2)throw Error("First original import");
  out=out.replace(oldImport,newImport).replace(/The 231 strict prime ranks below prove the registered slope-19 bound\. The first 454 block boundaries use the previously checked slope-18 sieve cutoff\./,
    "A single sequence of 769 strict prime-rank lower bounds proves the four registered slopes. Increasing the slope at each terminal preserves all earlier lower bounds. The numerical sieve uses the two cutoffs of the stock-accepted single-slope proof.");
  for(const [side,h] of halves.entries()){
    const cutoff=side===0?h.body.indexOf("private abbrev FullBlock"):h.body.indexOf(options+"private noncomputable def early1");
    if(cutoff<0)throw Error("Missing original public helpers");
    out+=h.body.slice(0,cutoff);
    const left=h.body.indexOf("theorem point {"), right=h.body.indexOf(" := by", h.body.indexOf(": Nat.primeCounting\' arg = n",left));
    if(left<0||right<0)throw Error("Missing original point signature");
    const sig=h.body.slice(left,right).replace("theorem point {","private theorem lowerRank {").replace(": Nat.primeCounting' arg = n",": n ≤ Nat.primeCounting' arg");
    out+=options+sig.replace("{start base arg n : ℕ}", "{start base : ℕ}").replace("(t f : ℕ)", "(arg n t f : ℕ)")+" :=\n  (point (arg := arg) (n := n) t f anchor ok row index pos lower upper count).ge\n\n";
    out+=`
private def runEnd (start : ℕ) : List ℕ → ℕ
  | [] => start
  | _ :: tail => runEnd (start+262144) tail

private def runCount (base : ℕ) : List ℕ → ℕ
  | [] => base
  | next :: tail => runCount next tail

private def runChecks (start base : ℕ) : List ℕ → Bool
  | [] => true
  | next :: tail => validRows 262144 (segTab start 262144 primesTable) base [(262144,next)] &&
      runChecks (start+262144) next tail

private theorem certifiedRun {start base : ℕ} (stops : List ℕ) (anchor : Fc `+h.cut+` start = base)
    (checked : runChecks start base stops = true) : Fc `+h.cut+` (runEnd start stops) = runCount base stops := by
  induction stops generalizing start base with
  | nil => exact anchor
  | cons next tail ih =>
    change (validRows 262144 (segTab start 262144 primesTable) base [(262144,next)] &&
      runChecks (start+262144) next tail) = true at checked
    rw [Bool.and_eq_true] at checked
    have first : Checked start base [(262144,next)] := checked.1
    have nextBound : Fc `+h.cut+` (start+262144) = next :=
      boundary anchor first (List.mem_cons_self ..) rfl
    exact ih nextBound checked.2

`;
    for(let i=0;i<h.size;i++) {
      if(groups[side][i].length===0) {
        let end=i+1;
        while(end<h.size && end<i+8 && groups[side][end].length===0) end++;
        const values=counts[side].slice(i+1,end+1).map(v=>v.value);
        const list="["+values.join(",")+"]", begin=counts[side][i], last=counts[side][end];
        out+=options+"private noncomputable def blockRun"+i+" : PLift (runChecks "+begin.start+" "+begin.value+" "+list+" = true) := ⟨by decide +kernel⟩\n";
        out+="theorem boundary"+end+" : Fc "+h.cut+" "+last.start+" = "+last.value+" := certifiedRun "+list+" boundary"+i+" blockRun"+i+".down\n\n";
        i=end-1;
        continue;
      }
      const a=counts[side][i], b=counts[side][i+1], rows=groups[side][i];
      const pairs=new Map(rows.map(q=>[q.offset,q.f]));
      if(pairs.has(width)&&pairs.get(width)!==b.value)throw Error("Conflicting final row");
      pairs.set(width,b.value);
      const list="["+[...pairs].sort((a,b)=>a[0]-b[0]).map(([t,v])=>"("+t+","+v+")").join(",")+"]";
      out+=options+"private noncomputable def block"+i+" : PLift (Checked "+a.start+" "+a.value+" "+list+") := ⟨by decide +kernel⟩\n";
      out+="theorem boundary"+(i+1)+" : Fc "+h.cut+" "+b.start+" = "+b.value+" := boundary boundary"+i+" block"+i+".down\n";

      out+="\n";
    }
    for(const [j,s] of stages.entries()) {
      if(stageHalves[j].size!==1)throw Error("A stage crosses cutoff domains");
      if(!stageHalves[j].has(side))continue;
      out+="open W854.Forward\n"+options+"def values"+s.k+" : List ℕ := ["+s.originalRows.map(r=>r.next).join(",")+"]\n";
      out+=options+"theorem counts"+s.k+" : AllRanks (requirements "+s.k+" "+s.start+" values"+s.k+") :=\n  ⟨"+facts[j].join(",\n   ")+", trivial⟩\n\n";
    }
    out+="end W854."+h.name+"\n\n";
  }
  out+=`namespace W854.CombinedSlopes

open W854.Forward W854.SingleRank18 W854.LastRank19

theorem increasing_slope {i j : ℕ} (h : i ≤ j) (a : ℕ) : step i a ≤ step j a := by
  apply max_le_max le_rfl
  apply min_le_min_left
  exact Nat.succ_le_succ (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right (a + 1322164) h) 20868473))

theorem compare_iterates {i j : ℕ} (h : i ≤ j) (n x : ℕ) :
    (step i)^[n] x ≤ (step j)^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (increasing_slope h _).trans (step_mono j ih)

theorem extend_stage {k start spent finish target : ℕ} (values : List ℕ)
    (prior : start ≤ (step k)^[spent] 1)
    (bounds : AllRanks (requirements k start values))
    (cap : values.all (fun b => decide (b ≤ 1748116320732)) = true)
    (duration : values.length + spent = finish) (last : lastFrom start values = target) :
    target ≤ (step k)^[finish] 1 := by
  have along := follow k values prior (fromRanks k values cap (allRanks_sound bounds))
  rw [← Function.iterate_add_apply, duration, last] at along
  exact along

theorem finish_stage {k t m : ℕ} (hit : t ≤ (step k)^[m] 1) (within : m ≤ 850) :
    t ≤ (step k)^[850] 1 := by
  have tail := pad k 1 m (850-m)
  rw [Nat.add_sub_of_le within] at tail
  exact hit.trans tail
`;
  for(const [j,s] of stages.entries()){
    const earlier=j===0?"(show 1 ≤ (step 16)^[0] 1 from le_rfl)":"(stage"+stages[j-1].k+".trans (compare_iterates (i := "+stages[j-1].k+") (j := "+s.k+") (by decide) "+stages[j-1].total+" 1))";
    out+="\n"+options+"theorem stage"+s.k+" : "+s.terminal+" ≤ (step "+s.k+")^["+s.total+"] 1 :=\n  extend_stage values"+s.k+" "+earlier+" counts"+s.k+" (by decide +kernel) (by decide +kernel) (by decide +kernel)\n";
    out+="theorem bound"+s.k+" : "+s.terminal+" ≤ (step "+s.k+")^[850] 1 := finish_stage stage"+s.k+" (by decide)\n";
  }
  out+="\nend W854.CombinedSlopes\n\ntheorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by\n  intro k lower upper\n  rcases (show k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 by omega) with rfl | rfl | rfl | rfl\n";
  out+=stages.map(s=>"  · exact W854.CombinedSlopes.bound"+s.k).join("\n")+"\n";
  return {source:out,masks:groups.flat().length,occupied:groups.flat().filter(x=>x.length).length,
          facts:facts.flat().length,max_rows_per_mask:Math.max(...groups.flat().map(q=>q.length))};
}
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const read = name => fs.readFileSync(path.join(__dirname,name),"utf8");
const donor = read("../two-slope-split/proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H1.lean");
const sha = file => crypto.createHash("sha256").update(file).digest("hex");
if(sha(donor)!=="ebf43d85953f823bcc25cb82468ba952ea2df99e15d9394bd55659f220cfdbec")throw Error("Wrong original donor");
const targets = [[16,1868322],[17,5439831],[18,13035617],[19,30841311]];
const pi = primeRanks(590237555);
let x=1,total=0;
const stages=[];
for (const [k,terminal] of targets) {
  const start=x,originalRows=[];
  while(x<terminal) {
    const argument = Math.max(0,k*(x+1322164)-20868473),rank=pi.strict(argument);
    const next=Math.max(x,Math.min(1748116320732,rank+1));
    if(next<=x||next>terminal||originalRows.length>850)throw Error("Bad stage");
    originalRows.push({a:x,argument,rank,next});x=next;
  }
  const steps=originalRows.length;total+=steps;
  stages.push({k,terminal,originalRows,start,steps,total});
}
const made=combinedStock(donor,stages);
if(made.source!==read("OeisA247824.conjecture_2.R2.H2.R1.H1.lean")) throw Error("Source reproduction differs");
console.log(JSON.stringify({sha256:sha(made.source),masks:made.masks,ranks:made.facts,stages:stages.map(s=>[s.k,s.start,s.steps,s.total])}));
