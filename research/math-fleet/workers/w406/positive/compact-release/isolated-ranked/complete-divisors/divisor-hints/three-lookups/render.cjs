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

function fitMultiple(records,mods,sweeps) {
 const rows=records.map(([q,w,y,c,ds])=>({q:BigInt(q),n:q,w,y,c,ds,set:new Set(ds)}));
 const bins=mods.map(m=>Array.from({length:m},()=>[]));
 for(const r of rows){r.buckets=mods.map(m=>Number(r.q%BigInt(m)));r.buckets.forEach((b,t)=>bins[t][b].push(r));}
 const table=mods.map(m=>Array(m).fill("0"));
 function hit(r,v){if(v==="0")return false;const d=BigInt(v);return d===r.q*2n||d>1n&&d<r.q&&r.q%d===0n;}
 function tableHits(r,t){return hit(r,table[t][r.buckets[t]]);}
 const hist=[];
 for(let round=0;round<sweeps;round++){
  for(let t=0;t<mods.length;t++){
   for(let b=0;b<bins[t].length;b++){
    const cell=bins[t][b];const scores=new Map();
    for(const r of cell){
      if(mods.some((_,u)=>u!==t&&tableHits(r,u)))continue;
      for(const d of (r.y?r.ds:[String(2n*r.q)]))scores.set(d,(scores.get(d)||0)+r.w*r.c);
    }
    const ns=cell.filter(r=>!r.y);
    let best=0,choice="0";
    for(const [d,n] of scores){if(n<=best)continue;const v=BigInt(d);if(v%2n && ns.some(r=>v<r.q && r.q%v===0n))continue;best=n;choice=d;}
    table[t][b]=choice;
   }
  }
  let n=0,w=0,checks=0,positive=0,negative=0;
  for(const r of rows){let good=false;for(let t=0;t<mods.length;t++){checks+=r.w;if(tableHits(r,t)){good=true;break;}}if(!good){n++;w+=r.w*r.c;if(r.y)positive+=r.w*r.c;else negative+=r.w*r.c;}}
  hist.push({uncached_classes:n,remaining_gcds:w,positive,negative,lookups:checks});
 }
 const format=d=>BigInt(d)>9999999n?'0x'+BigInt(d).toString(16):d;
 const tableText=table.map(v=>v.map(format).join(',').length+3*Math.ceil(v.length/16));
 return {mods,table,hist,tableText};
}

function renderSeveralHints(source,fit) {
 const start=source.indexOf('private def divisorHints : Array ℕ := #[');
 const end=source.indexOf('private def isComp (q',start);
 const lower=source.indexOf('private lemma not_prime_of_w47Residual {q : ℕ}');
 const next=source.indexOf('private lemma not_prime_of_isComp ', lower);
 if (!(0<start&&start<end&&end<lower&&lower<next)) throw Error('Classifier source boundaries');
 const format=s=>BigInt(s)>9999999n?'0x'+BigInt(s).toString(16):s;
 const data=fit.table.map((elements,i)=>{
   const lines=[];for(let j=0;j<elements.length;j+=16)lines.push('  '+elements.slice(j,j+16).map(format).join(','));
   return 'private def hints'+i+' : Array ℕ := #[\n'+lines.join(',\n')+']\n';
 }).join('\n');
 const oldHint=source.slice(source.indexOf('private def divisorHint (q d'),source.indexOf('private def w47Residual (q',start));
 const choose='private def queryHint (q d : ℕ) (next : Unit → Bool) : Bool :=\n'+
   '  if Nat.beq (q+q) d then false\n  else if divisorHint q d then true\n  else next ()\n\n';
 const tests=fit.mods.map((m,i)=>'queryHint q ((hints'+i+'[q % '+m+']?).getD 0) (fun _ =>').join('\n  ');
 const func='private def w47Residual (q : ℕ) : Bool :=\n  '+tests+'\n  factorFallback q'+')'.repeat(fit.mods.length)+'\n\n';
 const rule='private lemma queryHint_sound {q d : ℕ} {next : Unit → Bool}\n'+
   '    (next_sound : next () = true → ¬q.Prime) (h : queryHint q d next = true) : ¬q.Prime := by\n'+
   '  unfold queryHint at h\n  split at h\n  · contradiction\n  · split at h\n    · rename_i hd\n'+
   '      simp only [divisorHint, hasProper, Bool.and_eq_true, nblt_t, nbeq_t] at hd\n'+
   '      exact compositeDivisor hd.1.1 hd.1.2 hd.2\n    · exact next_sound h\n\n';
 const sound='private lemma not_prime_of_w47Residual {q : ℕ} (h : w47Residual q = true) : ¬ q.Prime := by\n'+
   '  unfold w47Residual at h\n'+fit.mods.map((_,i)=>'  refine queryHint_sound ?_ '+(i?'h'+i:'h')+'\n  intro h'+(i+1)+'\n').join('')+
   '  exact factorFallback_sound h'+fit.mods.length+'\n\n';
 return source.slice(0,start)+data+'\n'+oldHint+choose+func+source.slice(end,lower)+rule+sound+source.slice(next);
}

const {readFileSync,writeFileSync,mkdirSync}=require('node:fs');
const {join,dirname}=require('node:path');
const {createHash}=require('node:crypto');
const sha=s=>createHash('sha256').update(s).digest('hex');
function read(path,expected,trim=false){let v=readFileSync(path,'utf8');if(trim)v=v.trim();if(sha(v)!==expected)throw Error('Input digest mismatch: '+path);return v;}
function main(){
  const [configfile,weightsfile,original,priorDir,outDir]=process.argv.slice(2);
  if(!outDir)throw Error('Expected config.json, original weighted base64 file, original shared-gcd Lean proof, prior generated root directory and output root directory');
  const config=JSON.parse(readFileSync(configfile,'utf8'));
  const base=read(original,config.original_immutable_proper_divisor_source.sha256);
  const packed=Buffer.from(read(weightsfile,config.frequency_weight_trimmed_sha256,true),'base64');
  const rows=classifyRows(base,decodeCorpus(packed)).map(r=>[String(r.q),r.weight,r.expected,r.calls,[...r.factors]]);
  for(const job of config.cases){
    const fit=fitMultiple(rows,job.mods,4);
    const previous=read(join(priorDir,job.target),job.input_sha256);
    const lean=renderSeveralHints(previous,fit);
    if(sha(lean)!==job.sha256||Buffer.byteLength(lean)!==job.bytes||job.bytes>524288)throw Error('Rendered Lean mismatch: '+job.name);
    if(fit.hist.at(-1).remaining_gcds!==job.gcds)throw Error('Forecast mismatch: '+job.name);
    const dest=join(outDir,job.target);mkdirSync(dirname(dest),{recursive:true});writeFileSync(dest,lean);
    console.log(JSON.stringify({role:job.name,bytes:job.bytes,sha256:job.sha256,query_classes:rows.length,final:fit.hist.at(-1)}));
  }
}
main();
