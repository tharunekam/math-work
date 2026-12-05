// Rebuild the complete zero-placeholder W844 H3 or H4 candidate byte for byte.
// Usage: node assemble-large.mjs <3|4> <upstream-clone> <math-work-clone> <output.lean>
// Fetch the original contributor PR heads #167887, #168753 and #188865 into the upstream clone.
import {execFileSync} from "node:child_process";
import {readFileSync,writeFileSync} from "node:fs";
const take=(repo,sha)=>execFileSync("git",["-C",repo,"cat-file","blob",sha],{encoding:"utf8",maxBuffer:4*1024*1024});
const dataFile=path=>readFileSync(new URL(path,import.meta.url),"utf8");
function segments(source) {
  const blocks=[], lines=source.split("\n");let level=0,begin=0;
  for(let i=0;i<lines.length;i++){
    if(/^(?:noncomputable )?section(?:\s|$)|^namespace /.test(lines[i])){
      if(level===0)begin=i;level++;
    }else if(/^end(?:\s+\S+)?\s*$/.test(lines[i])){
      if(--level===0)blocks.push(lines.slice(begin,i+1).join("\n"));
      if(level<0)throw Error("unbalanced source");
    }
  }
  if(level)throw Error("unclosed module scope");
  return blocks;
}
function assemble(z,full,blocks,helpers,smallTemplate,catCursor,catEnd,mid,rows) {
  const {n,x,Y,K,ans,id,cat}=z, I=n-2, y=Y-1, M=70368744177663;
  const [re,s,piY]=n===3?[1825,148,2498]:[2343,175,3350];
  const mod=v=>((v%M)+M)%M, sign=v=>v<0?"("+v+" : ℤ)":String(v);
  const own="W844Large"+n;
  const tiny={};
  for(const m of full.matchAll(new RegExp("def v"+I+"([PN])(\\d+) : leafSum [^\\n]*? = (\\d+) := by", "g"))) {
    const r=+m[2];tiny[r]=(tiny[r]||0)+(m[1]==='P'?1:-1)*Number(m[3]);
  }
  if(Object.keys(tiny).length!==6)throw Error("six signed levels required");
  const smallsum=Object.values(tiny).reduce((a,b)=>a+b,0);
  const last=rows.at(-1), q=last[2]-last[3], spec=smallsum+mid.exact_middle+cat;
  if(id-spec-q!==ans)throw Error("rank decomposition mismatch: "+JSON.stringify([n,smallsum,mid.exact_middle,cat,q,id]));
  const import0="import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1";
  const out=[import0,"import Mathlib.Data.Nat.BitIndices\nimport Mathlib.Data.Nat.Bitwise\nimport Mathlib.NumberTheory.ArithmeticFunction.Misc\nimport Mathlib.NumberTheory.ArithmeticFunction.Moebius\nimport Mathlib.NumberTheory.PrimeCounting\nimport Mathlib.Tactic","\n/-! The exact large-rank evaluation uses the prior LMO identities, masks and modular\ncertificates of @tushargupta-hy (upstream #167887, #168753 and #188865).\nThe arithmetic below checks absolute quotient states and Category I sums,\nand lifts all special-leaf computations to modulus 2^46−1. -/\n"];
  for(let b of blocks){
    const ns=b.match(/^namespace (\w+)/m)?.[1];
    if([ "H2P2Target"+I,"H2Mid"+I,"H2MidLit"+I,"RankMid","WordMid"].includes(ns))continue;
    if(ns==="H2EI"+I){out.push(catCursor);continue;}
    if(ns==="H2CatI"+I){out.push(catEnd);continue;}
    if(ns==="H2Finish"){b=b.split("theorem finish"+I+" (hm")[0]+"end H2Finish\nend";}
    if(ns==="H2Levels"&&b.includes("theorem inner"+I+"_2 :")){
      b=b.replace(new RegExp("(theorem inner"+I+"_(\\d+) : [^\\n]*?) ≡ \\d+ \\[ZMOD \\d+\\]","g"),(_,a,r)=>a+" ≡ "+sign(tiny[r])+" [ZMOD "+M+"]").replace(/(_ ok\d+) \d+\n/g,"$1 "+M+"\n");
    }
    out.push(b);
  }
  out.push(helpers);
  let p2="section\nopen Finset H2P2 H2Blocks H2TargetRank H2Rank H2WheelF H2FL\nnamespace "+own+"\n";
  p2+="abbrev C := Q "+[x,Y,K,262144,0].join(" ")+"\n";
  p2+="theorem state0 : C 0 (0,0) := Q_zero _ _ _ _ _\n";
  p2+="private theorem cut : ("+piY+":ℤ) ≡ (Nat.primeCounting "+y+" : ℤ) [ZMOD 0] := by rw [pi"+y+"] <;> rfl\n";
  p2+="theorem advance (a n t : ℕ) (u v : V) (h : C a u)\n    (hb : 3 ≤ t ∧ t ≤ 31111 := by decide)\n    (ht : t = "+Y+" ∨ (t ≤ "+Y+" ∧ "+Y+" ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)\n    (he : run (H1P2E.p2stepE "+x+" "+Y+" "+K+" 262144 0 2400 "+piY+" (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) : C (a+n) v :=\n  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide) (by decide) (by decide) ht cut (by decide) (by decide) h he\n";
  const pair=i=>"("+rows[i][1]+","+rows[i][2]+")";
  for(let a=0;a<last[0];a+=4){
    const j=Math.min(a+4,last[0]),t=a===0?Y:Math.min(Y,Math.floor(Math.sqrt(2*j*262144))+1);
    p2+="def state"+j+" : C "+j+" "+pair(j)+" := advance "+a+" "+(j-a)+" "+t+" "+pair(a)+" "+pair(j)+" state"+a+"\n";
  }
  let orig=full.slice(full.indexOf("theorem quotient :")).split("  have drop ")[0].replace(/\) % \d+ = \d+ := by/,") = "+q+" := by").replace("p2_final q"+last[0],"p2_final state"+last[0]);
  if(orig.includes("theorem finish_spec")||!orig.includes("rw [hn] at h"))throw Error("unexpected quotient block");
  p2+=orig+"  have drop (w : ℤ) (h : ("+last[3]+"+w) % 0 = "+last[2]+") : w = "+q+" := by simpa using (show w = "+q+" by simpa only [Int.emod_zero] at h; omega)\n  exact drop _ h\nend "+own+"\nend\n";
  p2=p2.replace(/:= by simpa using \(show w = \d+ by simpa only \[Int.emod_zero\] at h; omega\)/,":= by\n    simp only [Int.emod_zero] at h\n    omega");
  out.push(p2);
  const prefix=blocks.find(b=>b.match(/^namespace (\w+)/m)?.[1]==="H2MidLit"+I);
  let mm=prefix.slice(prefix.indexOf("def PL :"),prefix.indexOf("noncomputable def blockValueL"));
  mm=mm.replace(/\b(PL|NL|RL|ML)(_eq)?\b/g,(_,v,e)=>v+"m"+(e||""));
  const temp=smallTemplate.split("namespace W844T6\n")[6];
  mm+=temp.slice(temp.indexOf("noncomputable def blockValueL"),temp.indexOf("def m49152")).replace(/\b(555157672301|8218|864|89)\b/g,k=>String(({555157672301:x,8218:y,864:re,89:s})[k])).replace(/\bsorted\b/g,"sorted"+y).replace(/\b10\b/g,String(Math.ceil(Math.log2((y+1)/46))));
  const states=new Map([[0,0],...mid.states]);
  const geometry=[...full.matchAll(/^abbrev q(\d+) : Q \1 \d+ := advance (\d+) (\d+) (\d+) (\d+) \d+ \d+ \d+ q\d+/gm)];
  if(geometry.length!==mid.states.length)throw Error("middle checkpoint count disagreement");
  for(const [_,j,a,stride,oldW,nblock] of geometry){
    const d=states.get(+j),b=states.get(+a),W=Math.max(0,Math.ceil(Math.log2(+stride/46)));
    if(!Number.isInteger(d)||!Number.isInteger(b)||+j!==+a+stride*nblock)throw Error("missing middle checkpoint");
    mm+="def m"+j+" : QM "+j+" "+mod(d)+" := advM "+a+" "+stride+" "+W+" "+nblock+" "+mod(b)+" "+mod(d-b)+" "+mod(d)+" m"+a+"\n";
  }
  const A=geometry.at(-1)[1],middle=mod(mid.exact_middle);
  mm+="theorem middle : H2Finish.mid "+x+" "+y+" "+re+" % "+M+" = "+middle+" := by\n  have h := H2MiddleChain.finish (x := "+x+") (y := "+y+") (Re := "+re+") (s := "+s+") (d := 15) (A := "+A+") (M := "+M+") (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)\n  exact h.trans m"+A+"\n";
  out.push("section\nopen Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle H2MiddleRun H2TargetRank\nnamespace "+own+"\n"+mm+"end "+own+"\nend");
  let fin="section\nopen Finset H2Lmo H2EasyI H2Levels H2Finish H2Target H2CatI"+I+"\nnamespace "+own+"\n";
  fin+="theorem spec_res : Spec ("+y+"+1) "+y+" "+x+" % "+M+" = "+mod(spec)+" := by\n  have hs := (((((inner"+I+"_2.add inner"+I+"_3).add inner"+I+"_5).add inner"+I+"_7).add inner"+I+"_11).add inner"+I+"_13)\n  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r ("+y+"+1) "+y+" "+x+") ≡ "+sign(smallsum)+" [ZMOD "+M+"] :=\n    (H2Finish.small (fun r => H2Lmo.Inner r ("+y+"+1) "+y+" "+x+")).symm ▸ hs\n  rw [H2Finish.parts (x := "+x+") (y := "+y+") (Re := "+re+") (by decide) (by decide), catI_exact]\n  have hm := middle\n  unfold Int.ModEq at hsm\n  omega\n";
  fin+="theorem endpoint : Nat.primeCounting "+x+" = "+ans+" := by\n  have hq := quotient\n  have hs := spec_res\n  have hid := identity"+I+"\n  have hb : Nat.primeCounting "+x+" ≤ "+x+"+1 := by apply Nat.count_le\n  unfold remaining at hid\n  omega\nend "+own+"\nend\n\ntheorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H"+n+" := by\n  change "+(n===3?"382482495195 ≤ Nat.primeCounting 11092009835083 ∧ Nat.primeCounting 11092009835083 ≤ 382482495196":"Nat.primeCounting 30110134441897 ≤ 1003670521508")+"\n  rw ["+own+".endpoint] <;> decide\n";
  out.push(fin);
  return out.join("\n\n");
}
const [nArg,upstream,work,target]=process.argv.slice(2);const n=Number(nArg);
if(![3,4].includes(n)||!upstream||!work||!target)throw Error("expected endpoint number, upstream checkout, math-work checkout, and destination");
const common=take(upstream,"d5ea475988c77c992c738e53540978fbff041bb9");
const pos=common.indexOf("namespace H1P2E\n");const end=common.indexOf("end H1P2E\nend",pos)+13;
if(pos<0 || end<pos)throw Error("unexpected original recurrence");
const helpers=common.slice(common.lastIndexOf("section\n",pos),end);
const template=take(work,"b7fa4d1f852e7b5a701c548fc3407cead8ffbe8c");
const cfg=n===3?{n,x:11092009835083,Y:22302,K:3330467,ans:382482495196,id:22341888068,cat:-36839395577}:{n,x:30110134441897,Y:31111,K:5487271,ans:1003670521508,id:119285421455,cat:-97253575919};
const donor=take(upstream,n===3?"551c1005d0c7d4a7a44ec715bc5c16a939ab5397":"100659327d46e30967c072fd62e4833b81ba949f");
const cursor=take(work,n===3?"cbbb9bc7ea9dc5769d9e338ed4e8331549275274":"f888b1b267f5ad0f275fe2913151cceee06105b1");
const conclusion=take(work,n===3?"6859551de6ebbd91bc5eff8a38dec03b5552ab24":"c57e68d88c14637552e11825af4d7f856952fd46");
const mid=JSON.parse(dataFile("./H"+n+"-exact-middle.json"));
const rows=dataFile("./H"+n+"-P2.tsv").trim().split("\n").map(l=>l.split(" ").map(Number));
writeFileSync(target,assemble(cfg,donor,segments(donor),helpers,template,cursor,conclusion,mid,rows));
