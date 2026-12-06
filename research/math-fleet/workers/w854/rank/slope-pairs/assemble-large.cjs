"use strict";
const cp=require("node:child_process"),fs=require("node:fs"),path=require("node:path");
function assemble(donor,bands,original,data) {
  const strip=s=>s.split("\n").filter(l=>!l.startsWith("import ")&&!l.startsWith("#print axioms ")).join("\n").trim();
  const imports=donor.split("\n").filter(l=>l.startsWith("import Mathlib"));
  const pre=["import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2",...imports,"",
    "/-! The 465 strict prime ranks certify the registered bounds for slopes 18 and 19.",
    "The segmented sieve and popcount are due to @tushargupta-hy, the forward reduction",
    "to @Wrosoly. Khai-Hoan Nguyen-Dang found the counterexample to Zhi-Wei Sun’s conjecture. -/",
    "",strip(donor),"",strip(bands),"","namespace ForwardRanks854.Table",
    "open ForwardRanks854 ForwardRanks854.Bands H2SegT","",
    "private theorem atStop {A off stop value : ℕ} {rows : List (ℕ × ℕ)}",
    "    (h : Good A rows) (mem : (off,value) ∈ rows) (position : A+off=stop) : F stop=value := by",
    "  rw [← position]", "  exact h (off,value) mem","", 
    "private theorem atRank {A n off val : ℕ} {rows : List (ℕ × ℕ)}",
    "    (h : Good A rows) (mem : (off,val) ∈ rows)",
    "    (bounds : 24301 ≤ n ∧ n-1 < 24301^2 ∧ n/2=A+off) :",
    "    Nat.primeCounting' n=val+2700-1 :=",
    "  read (n := n) (i := A+off) (h (off,val) mem) bounds","",""];
  const queries=data.queries.filter(q=>q.k===18||q.k===19);
  const cuts=[...bands.matchAll(/^theorem ok(\d+) : PrimeList/gm)].map(m=>+m[1]).sort((x,y)=>x-y);
  const selected=new Map();for(const q of queries){if(!selected.has(q.block))selected.set(q.block,new Set());selected.get(q.block).add(q.offset);}
  const stats={points:queries.length,blocks:0,rows:0,cutoffs:{},odd_positions:0};
  const module=[];
  const opt="set_option maxRecDepth 250000 in\n";
  for(const q of data.segments){
    const {index:i,A,S,start,stop}=q, rows=q.rows.filter(([t])=>t===S||selected.get(i)?.has(t));
    const cut=A===0?24301:cuts.find(x=>2*(A+S)<x*x&&x<=24301);
    if(!cut||!rows.length||rows.at(-1)[1]!==stop)throw Error("Inconsistent segment "+i);
    stats.blocks++;stats.rows+=rows.length;stats.odd_positions+=S;stats.cutoffs[cut]=(stats.cutoffs[cut]||0)+1;
    module.push("private def r"+i+" : List (ℕ × ℕ) := ["+rows.map(([a,b])=>"("+a+","+b+")").join(",")+"]",
      opt+"private noncomputable def m"+i+" : PLift (verify (segTab "+A+" "+S+" p"+cut+") "+S+" 0 "+start+" r"+i+" = true) := ⟨by decide +kernel⟩",
      opt+"private theorem b"+i+" : Good "+A+" r"+i+" := certifyBlock "+A+" "+S+" "+cut+" "+start+" r"+i+" ok"+cut+" (by decide) "+(i?"e"+(i-1):"initial")+" m"+i+".down",
      opt+"private theorem e"+i+" : F "+(A+S)+" = "+stop+" := atStop (off := "+S+") b"+i+" (by decide) (by decide)","");
  }
  for(const q of queries)module.push(opt+"theorem q"+q.k+"_"+q.iteration+" : Nat.primeCounting' "+q.argument+" = "+q.rank+" := atRank (off := "+q.offset+") (val := "+q.val+") b"+q.block+" (by decide) (by decide)");
  const j=original.indexOf("end ForwardRanks854.Table"), a=original.indexOf("def values16",j), c=original.indexOf("def values18",a), z=original.indexOf("end W854.Assembly",c);
  if(j<0||a<j||c<a||z<c||queries.length!==465||stats.blocks!==563)throw Error("Source shape changed");
  const tail=original.slice(j,a)+original.slice(c,z)+"end W854.Assembly\n\n"+
    "theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2.H2 :=\n"+
    "  ⟨W854.Assembly.slope18, W854.Assembly.slope19⟩\n";
  return {lean:pre.join("\n")+module.join("\n")+"\n\n"+tail,stats};
}
const prefix="research/math-fleet/workers/w854/";
const ref=(sha,f)=>cp.execFileSync("git",["show",sha+":"+prefix+f],{encoding:"utf8",maxBuffer:4*1024*1024});
const donorPin="a2fb49483b8c8f0af47dea80543a7c4aa3a288cb", original="a33936b4333950a6dec8dd9bc82d524632f58ee5";
const r=assemble(ref(donorPin,"rank/compact/CompactDonor.lean"),ref(donorPin,"rank/compact/CompactBands.lean"),ref(original,"proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.lean"),JSON.parse(ref(original,"rank/intervals.json")));
if (r.lean!==fs.readFileSync(path.join(__dirname,"proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.lean"),"utf8")) throw Error("Registered upper child is not the pinned reconstruction");
console.log(JSON.stringify({...r.stats,bytes:Buffer.byteLength(r.lean,"utf8")}));
