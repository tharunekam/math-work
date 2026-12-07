#!/usr/bin/env node
"use strict";
const fs=require("node:fs"), path=require("node:path"), crypto=require("node:crypto");
const inputs=require("./inputs.json");
const [repository,weights,output]=process.argv.slice(2);
if (!output) throw Error("Usage: node reproduce.cjs <math-work checkout> <weighted-query-file.b64> <output directory>");
const hash=input=>crypto.createHash("sha256").update(input).digest("hex");
function source(record) {
  const data=fs.readFileSync(path.join(repository,record.path));
  if(hash(data)!==record.sha256) throw Error("Changed source "+record.path);
  return data.toString("utf8");
}
function decodeCorpus(bytes) {
  let offset = 0;
  function integer() {
    let value = 0n, shift = 0n;
    do {
      if (offset >= bytes.length || shift > 126n) throw Error("Truncated weighted query");
      const b = bytes[offset++];
      value += BigInt(b & 127) << shift;
      if (b < 128) return value;
      shift += 7n;
    } while (true);
  }
  let q = 0n;
  const rows = [];
  while (offset < bytes.length) {
    q += integer();
    const n = integer();
    rows.push({q, weight:Number(n / 2n), expected:n % 2n === 1n});
  }
  if (rows.length !== 62951) throw Error("Missing original weighted queries");
  return rows;
}

function classifyRows(source, rows) {
  const bins = source.match(/private def w47FactorBins : Array ℕ := #\[([\s\S]*?)\]/)[1].split(",").map(x => BigInt(x.trim()));
  const shared = BigInt(source.match(/let g := Nat.gcd q (0x[0-9a-f]+)/)[1]);
  const body = source.slice(source.indexOf("private def w47Residual"), source.indexOf("private def isComp (q"));
  const extras = [...body.matchAll(/hasProper q \(Nat.gcd q (0x[0-9a-f]+)\)/g)].map(x => BigInt(x[1]));
  const except = new Set([...source.match(/private def parentRetained[^\n]+/)[0].matchAll(/Nat.beq q (\d+)/g)].map(x => BigInt(x[1])));
  if (bins.length !== 251 || extras.length !== 3 || except.size !== 4) throw Error("Classifier input");
  const primes = [2];
  for (let n=3; n<=3500; n+=2) if (primes.every(p=>p*p>n || n%p!==0)) primes.push(n);
  const small = primes.map(BigInt);
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  for (const row of rows) {
    const q = row.q, candidates = new Set(), local = bins[Number(q % 251n)];
    const proper = d => 1n < d && d < q;
    if (row.expected) {
      for (const p of small) if (p<q && q%p===0n) candidates.add(String(p));
      for (const v of [shared,local,...extras]) {
        const d=gcd(q,v);
        if (proper(d)) candidates.add(String(d));
      }
      if (!candidates.size) throw Error("Missing divisor at "+q);
    }
    let calls=0, answer=false;
    if (!except.has(q)) {
      calls++;
      const g=gcd(q,shared);
      answer=proper(g);
      if (!answer) {
        calls++;
        const h=gcd(q,local);
        answer=proper(h);
        if (!answer && (g===q || h===q)) for (const v of extras) {
          calls++;
          if (proper(gcd(q,v))) { answer=true; break; }
        }
      }
    }
    if (answer!==row.expected) throw Error("Changed predecessor classifier at "+q);
    row.factors=candidates;
    row.calls=calls;
  }
  return rows;
}

function selectHints(rows, modulus) {
  const scores=Array.from({length:modulus},()=>new Map()), negative=Array.from({length:modulus},()=>[]);
  const m=BigInt(modulus);
  for (const row of rows) {
    const i=Number(row.q%m),score=row.weight*row.calls;
    if (!row.expected) {
      negative[i].push(row.q);
      scores[i].set(String(row.q*2n),score);
    } else {
      for (const d of row.factors) scores[i].set(d,(scores[i].get(d)||0)+score);
    }
  }
  return scores.map((s,i) => {
    let best=0,chosen="0";
    for (const [word,score] of s) {
      if (score<=best) continue;
      const d=BigInt(word);
      if (d%2n && negative[i].some(q=>q>d && q%d===0n)) continue;
      best=score; chosen=word;
    }
    return chosen;
  });
}

function isolateFortySeven(parent,original) {
  const loc=(s,p)=>{const i=s.indexOf(p);if(i<0||s.indexOf(p,i+1)>=0)throw Error("Expected single source boundary "+p);return i;};
  const a=loc(parent,"theorem target_iff_hasWitness");
  const b=parent.indexOf("end MathFleet.W114",a);
  const c=loc(parent,"/- State-dependent certificate for the zero-three descendants");
  const d=loc(parent,"/- Recover the cutoff after the requested number");
  const e=loc(parent,"/- The finite witness for the 19 to 31 to 43 branch");
  const f=loc(original,"/- The exact level-45 witness at 47");
  if (!(a<b&&b<c&&c<d&&d<e)) throw Error("Source components out of order");
  return original.split("\n")[0]+parent.slice(parent.indexOf("\n"),a)+parent.slice(b,c)+parent.slice(d,e)+original.slice(f);
}

function withDivisorHints(source,values) {
  function rep(s,a,b) {if (s.split(a).length!==2)throw Error("Unexpected occurrence of "+a);return s.replace(a,()=>b);}
  const words=values.map(v=>BigInt(v)>9999999n?"0x"+BigInt(v).toString(16):String(v));
  const lines=[];for(let i=0;i<words.length;i+=16)lines.push("  "+words.slice(i,i+16).join(","));
  let s=rep(source,"private def w47Residual (q : ℕ)","private def factorFallback (q : ℕ)");
  const table="/- The table proposes divisors and records selected queries to retain. A true answer requires a checked proper divisor. -/\n"+
    "private def divisorHints : Array ℕ := #[\n"+lines.join(",\n")+"]\n\n"+
    "private def divisorHint (q d : ℕ) : Bool :=\n"+
    "  and (hasProper q d) (Nat.beq (q % d) 0)\n\n"+
    "private def w47Residual (q : ℕ) : Bool :=\n"+
    "  let d := (divisorHints[q % "+values.length+"]?).getD 0\n"+
    "  and (not (Nat.beq (q+q) d)) (or (divisorHint q d) (factorFallback q))\n\n";
  s=rep(s,"private def isComp (q : ℕ)",table+"private def isComp (q : ℕ)");
  s=rep(s,"private lemma not_prime_of_w47Residual {q : ℕ} (h : w47Residual q = true)","private lemma factorFallback_sound {q : ℕ} (h : factorFallback q = true)");
  s=rep(s,"simp only [w47Residual, Bool.and_eq_true, Bool.or_eq_true] at h","simp only [factorFallback, Bool.and_eq_true, Bool.or_eq_true] at h");
  const sound="private lemma not_prime_of_w47Residual {q : ℕ} (h : w47Residual q = true) : ¬ q.Prime := by\n"+
    "  simp only [w47Residual, Bool.and_eq_true, Bool.or_eq_true] at h\n"+
    "  rcases h.2 with hd | rest\n"+
    "  · simp only [divisorHint, hasProper, Bool.and_eq_true, nblt_t, nbeq_t] at hd\n"+
    "    exact compositeDivisor hd.1.1 hd.1.2 hd.2\n"+
    "  · exact factorFallback_sound rest\n\n";
  return rep(s,"private lemma not_prime_of_isComp ",sound+"private lemma not_prime_of_isComp ");
}

const parent=source(inputs.parent), child=isolateFortySeven(parent,source(inputs.original_h1));
const tape=fs.readFileSync(weights,"utf8").trim();
if(hash(tape)!==inputs.weights_trimmed_sha256)throw Error("Changed weighted query tape");
const rows=classifyRows(parent,decodeCorpus(Buffer.from(tape,"base64")));
for (const target of inputs.targets) {
  const chosen=selectHints(rows,target.modulus);
  const result=withDivisorHints(target.role==="complete-parent"?parent:child,chosen);
  if (Buffer.byteLength(result)!==target.bytes||hash(result)!==target.sha256) throw Error("Different "+target.role+" source");
  const destination=path.join(output,target.path);
  fs.mkdirSync(path.dirname(destination),{recursive:true});
  fs.writeFileSync(destination,result);
}
