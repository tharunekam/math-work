import {readFileSync,writeFileSync} from "node:fs";
import {resolve} from "node:path";

function makeSmallPhi(limit) {
  if(![1024,2048,4096,8192].includes(limit))throw Error("Unsupported limit");
  const basePrimes=[2,3,5,7,11],extra=[13,17,19,23],wheel=new Uint16Array(limit);
  const vals=[0,0,0,0],ranks=Array.from({length:4},()=>new Uint16Array(limit));
  let order=0;const records=[vals.slice()];
  for(let x=1;x<limit;x++){
    if(basePrimes.every(p=>x%p!==0)){
      order++;
      for(let a=0;a<4;a++)if(extra.slice(0,a+1).every(p=>x%p!==0))vals[a]++;
      records.push(vals.slice());
    }
    wheel[x]=order;for(let a=0;a<4;a++)ranks[a][x]=vals[a];
  }
  const width=Math.ceil(Math.log2(1+Math.max(...vals))),field=(1n<<BigInt(width))-1n;
  const pages=[];
  for(let j=0;j<records.length;j++){
    let row=0n;for(let a=0;a<4;a++)row|=BigInt(records[j][a])<<BigInt(width*a);
    const i=j>>6;pages[i]=(pages[i]??0n)|(row<<BigInt(4*width*(j%64)));
  }
  function query(a,x) {
    if(a===0)return wheel[x];
    const w=wheel[x];
    return Number((pages[w>>6]>>BigInt(4*width*(w%64)+width*(a-1)))&field);
  }
  for(let a=1;a<=4;a++)for(let x=0;x<limit;x++){
    if(query(a,x)!==ranks[a-1][x]||query(a,x)!==query(a-1,x)-query(a-1,Math.floor(x/extra[a-1])))throw Error("False cutoff recurrence at "+a+","+x);
  }
  function tree(lo,hi,indent) {
    if(hi-lo===1)return indent+"0x"+pages[lo].toString(16);
    const mid=Math.floor((lo+hi)/2);
    return indent+"if i < "+mid+" then\n"+tree(lo,mid,indent+"  ")+"\n"+indent+"else\n"+tree(mid,hi,indent+"  ");
  }
  function join(lo,hi,indent) {
    if(hi-lo<=64)return indent+"(by decide +kernel)";
    const mid=Math.floor((lo+hi)/2);
    return indent+"(joinOK (f := stepOK) "+(mid-lo)+" "+(hi-mid)+" "+lo+"\n"+
      join(lo,mid,indent+"  ")+"\n"+join(mid,hi,indent+"  ")+")";
  }
  const pair=a=>"cached "+a+" x = cached "+(a-1)+" x - cached "+(a-1)+" (x/cutoff "+a+")";
  const output=`import FixedSound\nimport RankCutoffs\n\nnamespace A257926Finite.Legendre.SmallPhi\n\nprivate def page (i : ℕ) : ℕ :=\n${tree(0,pages.length,"  ")}\n\ndef cached (a x : ℕ) : ℕ :=\n  let w := wheel x\n  if a = 0 then w else\n    (page (w/64) >>> (${4*width}*(w%64) + ${width}*(a-1)))%${2**width}\n\nprivate abbrev Steps (x : ℕ) :=\n  ${[1,2,3,4].map(pair).join(" ∧\\n  ").replaceAll("\\n","\n")}\n\nprivate def stepOK (x : ℕ) := decide (Steps x)\n\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\nprivate theorem allSteps : allOK stepOK ${limit} 0 = true := by\n  exact\n${join(0,limit,"    ")}\n\nprivate theorem step {a x : ℕ} (ha : a < 4) (hx : x < ${limit}) :\n    cached (a+1) x = cached a x - cached a (x/cutoff (a+1)) := by\n  have h : Steps x := of_decide_eq_true (getOK ${limit} 0 x (Nat.zero_le _) (by omega) allSteps)\n  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega\n  · exact h.1\n  · exact h.2.1\n  · exact h.2.2.1\n  · exact h.2.2.2\n\ntheorem correct (a : ℕ) : ∀ x : ℕ, a ≤ 4 → x < ${limit} → cached a x = phi x (cutoff a) := by\n  induction a with\n  | zero =>\n    intro x _ _\n    exact wheel_correct x\n  | succ a ih =>\n    intro x ha hx\n    have h1 := ih x (by omega) hx\n    have hy : x/cutoff (a+1) < ${limit} := lt_of_le_of_lt (Nat.div_le_self x _) hx\n    have h2 := ih (x/cutoff (a+1)) (by omega) hy\n    have hs := phi_step (cutoff_next a (by omega)) x\n    rw [step (a := a) (x := x) (by omega) hx, h1, h2]\n    omega\n\ndef terminal (small : ℕ → ℕ) (a x : ℕ) : Option ℕ :=\n  if a ≤ 4 ∧ x < ${limit} then some (cached a x) else Machine.fixedTerminal small a x\n\ntheorem terminal_spec {small : ℕ → ℕ} (fs : Machine.Facts small) {a x v : ℕ}\n    (ha : a < 1868) (hx : x < Machine.xBound) (he : terminal small a x = some v) :\n    phi x (cutoff a) = v := by\n  by_cases h : a ≤ 4 ∧ x < ${limit}\n  · have eq : cached a x = v := Option.some.inj (by simpa only [terminal, if_pos h] using he)\n    exact (correct a x h.1 h.2).symm.trans eq\n  · exact Machine.fixedTerminal_spec fs ha hx (by simpa only [terminal,if_neg h] using he)\n\nend A257926Finite.Legendre.SmallPhi\n`;
  return {output,limit,width,ordinals:records.length,pageCount:pages.length,exactChecks:4*limit,hexDigits:pages.reduce((n,p)=>n+p.toString(16).length,0)};
}

function applySmallPhi(source,module) {
  const m=source.match(/^section FromFoldRank\n([\s\S]+?)\nend FromFoldRank$/m);
  if(!m || source.includes("section FromSmallPhi"))throw Error("Expected original FoldRank section");
  if((m[1].match(/Machine\.fixedTerminal\b/g)||[]).length!==3 || (m[1].match(/Machine\.fixedTerminal_spec\b/g)||[]).length!==2)throw Error("Unexpected FoldRank evaluator interface");
  const content=module.replace(/^import .+\n/gm,"").trim();
  const fold=m[1].replaceAll("Machine.fixedTerminal","SmallPhi.terminal");
  return source.replace(m[0],"section FromSmallPhi\n"+content+"\nend FromSmallPhi\n\nsection FromFoldRank\n"+fold+"\nend FromFoldRank");
}

const [input,target,limitText] = process.argv.slice(2);
if(!input || !target || resolve(input)===resolve(target))throw Error("Usage: node small-phi.mjs INPUT.lean DISTINCT_OUTPUT.lean [4096]");
const {output:module,...report}=makeSmallPhi(Number(limitText??4096));
const source=applySmallPhi(readFileSync(input,"utf8"),module);
writeFileSync(target,source);
console.log(JSON.stringify(report));
