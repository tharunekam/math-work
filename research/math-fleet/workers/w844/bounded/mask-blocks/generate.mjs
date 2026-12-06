import fs from "node:fs";
import path from "node:path";

function prepareMasks(base, chunkSize = 512) {
  const upper = 31110;
  const width = upper + 1;
  const small = Array(width).fill(true);
  small[0] = small[1] = false;
  const primes = [];
  for (let p = 2; p <= upper; p++) {
    if (!small[p]) continue;
    primes.push(p);
    for (let k = p*p; k <= upper; k += p) small[k] = false;
  }
  const chunks = [];
  let parity = 0n;
  for (let start = 0; start < primes.length; start += chunkSize) {
    const block = primes.slice(start, start + chunkSize);
    for (const p of block) {
      const depth = Math.floor(Math.log2(Math.floor(width / p))) + 1;
      let bits = 1n;
      for (let i = 0; i < depth; i++) bits |= bits << (BigInt(p) << BigInt(i));
      parity ^= bits;
    }
    chunks.push({block, parity});
  }
  let square = (1n << BigInt(width)) - 2n;
  for (let m = 2; m <= 176; m++) {
    for (let j = m*m; j < width; j += m*m) square &= ~(1n << BigInt(j));
  }
  const pos = BigInt(base.match(/^def PLm : ℕ := (\d+)$/m)[1]);
  const neg = BigInt(base.match(/^def NLm : ℕ := (\d+)$/m)[1]);
  if ((square & parity) !== neg || (square ^ neg) !== pos) throw Error("Original sign masks disagree");
  // Verify the parity construction through independent integer factorization.
  let checked = 0;
  for (let n = 1; n <= upper; n++) {
    let k=n, count=0, squarefree=true;
    for (const p of primes) {
      if (p*p>k) break;
      if (k%p!==0) continue;
      count++; k/=p;
      if (k%p===0) squarefree=false;
      while (k%p===0) k/=p;
    }
    if (k>1) count++;
    const bit=1n<<BigInt(n);
    if (((parity&bit)!==0n)!==(count%2===1) || ((square&bit)!==0n)!==squarefree) throw Error(`Factorization failed at ${n}`);
    checked++;
  }
  const opt = "set_option maxRecDepth 200000 in\n";
  const list = chunks.map((x,i)=>`def primeChunk${i} : List ℕ := [${x.block.join(",")}]\n`).join("");
  const roster = chunks.map((_,i)=>"primeChunk"+i).join(" ++ ");
  const primeData = `\n${list}\ndef primeRoster : List ℕ := ${roster}\n${opt}private noncomputable def rosterSeal : PLift (primes 31110 = primeRoster) := ⟨by decide +kernel⟩\ntheorem roster_eq : primes 31110 = primeRoster := rosterSeal.down\n`;
  let code = `private theorem xorFold_append (l r : List (ℕ × ℕ)) (z : ℕ) :\n    H2Small.xorFold (l ++ r) z = H2Small.xorFold r (H2Small.xorFold l z) := by\n  induction l generalizing z with\n  | nil => rfl\n  | cons e t ih => exact ih _\n\nprivate noncomputable def parityRun (xs : List ℕ) (z : ℕ) : ℕ :=\n  H2Small.xorFold (H2Masks.lmap (H2Masks.mEntry 31111) xs) z\n\nprivate theorem parityRun_append (a b : List ℕ) (z : ℕ) :\n    parityRun (a ++ b) z = parityRun b (parityRun a z) := by\n  simp only [parityRun, H2Masks.lmap_eq, List.map_append, xorFold_append]\n\n`;
  let rewrites = [];
  for (let i=0;i<chunks.length;i++) {
    const prior = i === 0 ? "0" : `parityValue${i-1}`;
    code += `private def parityValue${i} : ℕ := 0x${chunks[i].parity.toString(16)}\n`;
    code += `${opt}private noncomputable def parityCheck${i} : PLift (parityRun W844Order.primeChunk${i} ${prior} = parityValue${i}) := ⟨by decide +kernel⟩\n`;
    if(i<chunks.length-1)rewrites.push("parityRun_append");
    rewrites.push(`parityCheck${i}.down`);
  }
  const end = chunks.length - 1;
  code += `\nprivate theorem parity_exact : H2Masks.parMask 31111 (primes 31110) = parityValue${end} := by\n  change parityRun (primes 31110) 0 = _\n  rw [W844Order.roster_eq]\n  unfold W844Order.primeRoster\n  rw [${rewrites.join(", ")}]\n\nprivate def squareValue : ℕ := 0x${square.toString(16)}\n${opt}private noncomputable def squareCheck : PLift (H2Masks.sqMask 31111 175 = squareValue) := ⟨by decide +kernel⟩\n\ntheorem NLm_eq : NLm = negMask 31110 175 (primes 31110) := by\n  unfold negMask\n  rw [squareCheck.down, parity_exact]\n  decide +kernel\n\ntheorem PLm_eq : PLm = posMask 31110 175 (primes 31110) := by\n  unfold posMask\n  rw [← NLm_eq, squareCheck.down]\n  decide +kernel\n`;
  const marker="set_option maxRecDepth 200000 in\ndef sortedB31110 : incFrom (primes 31110) 0 = true := by decide +kernel";
  if(base.split(marker).length!==2) throw Error("No unique original roster check");
  const v=base.indexOf("set_option maxRecDepth 200000 in\nprivate noncomputable def sealed_PLm_eq");
  const stop=base.indexOf("set_option maxRecDepth 200000 in\nprivate noncomputable def sealed_RLm_eq",v);
  if(v<0||stop<0)throw Error("No unique original mask block");
  let out = (base.slice(0,v)+code+base.slice(stop)).replace(marker,primeData+opt+"def sortedB31110 : incFrom (primes 31110) 0 = true := by\n  rw [roster_eq]\n  decide +kernel");
  for(const part of ["RLm","MLm"]){
    const needle=new RegExp("(private noncomputable def sealed_"+part+"_eq : PLift \\([^\\n]+?\\)) := ⟨by decide \\+kernel⟩");
    if(!needle.test(out))throw Error("Lost "+part);
    out=out.replace(needle,"$1 := ⟨by rw [W844Order.roster_eq]; decide +kernel⟩");
  }
  return {out, primeData, code, rows:chunks.map(({block,parity},i)=>({index:i,first:block[0],last:block.at(-1),count:block.length,parity_bits:parity.toString(2).length})), checked};
}

function maskPilot(integrated) {
  const lines=integrated.split("\n");
  function declaration(name, selectLast=false) {
    const target = new RegExp("^(?:(?:private |noncomputable )*)?(?:def|theorem) "+name+"(?:\\s|$)");
    const starts=lines.flatMap((s,i)=>target.test(s)?[i]:[]);
    if(!starts.length)throw Error("Missing "+name);
    const a=selectLast?starts.at(-1):starts[0];
    let b=a+1; while(b<lines.length&&(lines[b].startsWith(" ")||!lines[b].trim()))b++;
    return lines.slice(a,b).join("\n").trimEnd()+"\n";
  }
  const ns=(name,names)=>"namespace "+name+"\n"+names.map(n=>declaration(n)).join("\n")+"end "+name+"\nopen "+name+"\n";
  let x=`import Lean\n\n/-! This native memory pilot uses the same computational definitions as the 31,110 prime row in the full registered A247824 proof. The mask construction and periodic sieve are due to @tushargupta-hy; the seven partial parity certificates are @tharunekam's. -/\nlocal notation "ℕ" => Nat\n`;
  x+=ns("H2Seg",["periodic","cpat","sieveSeg"]);
  x+=ns("H2Small",["landFold","xorFold"]);
  x+=ns("H2Enum",["enumAcc"]);
  x+=ns("H2Masks",["lmap","lmap_eq","depthC","cEntry","mEntry","sqPats","sqMask","parMask","negMask","posMask","roughMask"]);
  x+=ns("H2PrimeData",["depthOf","oddPats","oddTab","lmapN","primesE"]);
  x+=ns("H2TargetOrd",["primes"]);
  x+="namespace W844Order\n"+declaration("incFrom");
  x+=integrated.slice(integrated.indexOf("def primeChunk0"),integrated.indexOf("theorem sorted31110"))+"end W844Order\nopen W844Order\n";
  x+="namespace W844Large4\n"+declaration("prior")+declaration("primesIn",true);
  x+=integrated.slice(integrated.indexOf("def PLm : ℕ :="),integrated.indexOf("noncomputable def blockL (A S"));
  x+=["PLm_eq","NLm_eq","RLm_eq","MLm_eq"].map(n=>"#print axioms "+n).join("\n")+"\nend W844Large4\n";
  return x;
}

const [inputs, outputs]=process.argv.slice(2);
if (!inputs || !outputs) throw new Error("Usage: node generate.mjs <atomic-blocks/proofs> <mask-blocks>");
fs.mkdirSync(path.join(outputs,"proofs"),{recursive:true});
const files=fs.readdirSync(inputs).filter(f=>f.endsWith(".lean")).sort();
for (const [index,file] of files.entries()) {
  const input=fs.readFileSync(path.join(inputs,file),"utf8");
  const candidate=prepareMasks(input);
  fs.writeFileSync(path.join(outputs,"proofs",file),candidate.out);
  if (index===0) fs.writeFileSync(path.join(outputs,"MaskPilot.lean"),maskPilot(candidate.out));
}
