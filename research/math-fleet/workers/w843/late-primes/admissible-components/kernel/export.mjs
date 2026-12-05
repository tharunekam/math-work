import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, dirname } from "node:path";
import { fileURLToPath } from "node:url";

function solve(k, wantProof=true) {
  const ds=[1,8,39,94,225,533,900,1479,3454,4423];
  const maxQ=[3,5,7,7,23,31,29,59,41,59];
  const d=ds[k-1], ps=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59].filter(p=>p<=maxQ[k-1]);
  const split=xs=>{const out=[];for(const n of xs){const c=out.at(-1);if(c && n-c.at(-1)<=k)c.push(n);else out.push([n]);}return out;};
  const diameter=xs=>xs.length?xs.at(-1)-xs[0]:0;
  let m=1, qs=[], origin, support;
  for(const q of ps){m*=q;qs.push(q);let last=1;for(let i=2;i<=m+1;i++)if(qs.every(p=>i%p)){if(i-last>k){origin=i;break;}last=i;}if(origin!==undefined){support=Array.from({length:m},(_,i)=>i+origin).filter(n=>qs.every(q=>n%q));break;}}
  if(!support)throw Error('no wheel');
  const counts={prime:0,arms:0,bands:0,cuts:0,levels:0};
  function visit(xs, depth) {
    counts.levels=Math.max(depth,counts.levels);
    const parts=split(xs), hard=parts.flatMap((c,i)=>diameter(c)>d?[i]:[]);
    if(!hard.length){counts.bands++;return wantProof?{b:parts.map(t=>[t[0],t.at(-1),t.length])}:null;}
    if(parts.length>1){
       const middle=hard.length>1?hard[Math.floor(hard.length/2)]:hard[0]>0?hard[0]:1;
       const left=parts.slice(0,middle).flat(),right=parts.slice(middle).flat();
       counts.cuts++;const l=visit(left,depth+1),r=visit(right,depth+1);
       return wantProof?{c:left.at(-1),l,r}:null;
    }
    let choice,score=Infinity;
    for(const p of ps){if(xs.length<p || new Set(xs.map(n=>n%p)).size<p)continue;
      let potential=0;
      for(let r=0;r<p;r++)for(const c of split(xs.filter(n=>n%p!==r)))if(diameter(c)>d)potential+=(diameter(c)-d)**2;
      if(potential<score){score=potential;choice=p;}if(!score)break;
    }
    if(!choice)throw Error('upper bound failed at '+xs.length+' sites '+diameter(xs));
    counts.prime++;counts.arms+=choice;
    let arms=Array.from({length:choice},(_,r)=>visit(xs.filter(n=>n%choice!==r),depth+1));
    return wantProof?{p:choice,a:arms}:null;
  }
  const cert=visit(support,1);return {gap:k,diameter:d,wheel:qs,origin,period:m,primes:ps,support,cert,counts};
}

function attaining(row){
 const k=row.gap,d=row.diameter,H=(xs)=>xs.at(-1)-xs[0];
 const split=xs=>{const out=[];for(const x of xs){let a=out.at(-1);if(a&&x-a.at(-1)<=k)a.push(x);else out.push([x]);}return out};
 function smallMissing(xs){for(let p=3;p<=xs.length;p+=2){let seen=new Set(xs.map(x=>x%p));if(seen.size===p)return p;}return 0}
 function solve(xs,c){
   for(const a of split(xs)){if(H(a)<d)continue;
     if(c?.b){const p=smallMissing(a);if(!p){if(H(a)!==d)throw Error('unbounded');return a;}for(let r=0;r<p;r++){const t=solve(a.filter(x=>x%p!==r),{b:1});if(t)return t;}}
     else if(c?.c!==undefined){const t=solve(a.filter(x=>x<=c.c),c.l)??solve(a.filter(x=>x>c.c),c.r);if(t)return t;}
     else {for(let r=0;r<c.p;r++){const t=solve(a.filter(n=>n%c.p!==r),c.a[r]);if(t)return t;}}
   }
 }
 const xs=solve(row.support,row.cert);if(!xs)throw Error('no attaining tuple');const points=xs.map(x=>x-xs[0]);
 const absent=Array(d+2).fill(0);
 for(let p=3;p<d+2;p+=2){const seen=new Set(points.map(x=>x%p));let r=0;while(seen.has(r))r++;if(r>=p)throw Error('bad tuple');absent[p]=r;}
 return {points,absent};
}

function globalUpper(row) {
 const {gap:k,diameter:d,origin:o,period:m,wheel}=row;
 const coeff=wheel.map(p=>{const base=m/p;let i=1;while((base*i)%p!==1)i++;return base*i});
 const add=(m-o%m)%m;
 const term=p=>'('+p+'-r'+p+'.val)';
 let lines=['theorem upper {x : Nat} {xs : List Nat} (w : Walk '+k+' x xs) (adm : Admissible primes (x::xs)) :',
   '    ∀ n ∈ x::xs, n-x ≤ '+d+' := by'];
 for(const p of wheel)lines.push('  obtain ⟨r'+p+', missing'+p+'⟩ := adm '+p+' (by decide +kernel)');
 const expression=[add,...wheel.map((p,i)=>coeff[i]+'*'+term(p))].join(' + ');
 lines.push('  let translation : Nat := '+expression);
 for(let i=0;i<wheel.length;i++){
    const p=wheel[i],qs=[(o+add)/p,...wheel.map((q,j)=>((coeff[j]-(j===i?1:0))/p)+'*'+term(q))].join(' + ');
    lines.push('  have shift'+p+' : ('+o+'+translation)%'+p+' = '+term(p)+'%'+p+' := by',
      '    have eq : '+o+'+translation = '+term(p)+'+'+p+'*('+qs+') := by',
      '      dsimp only [translation]','      omega','    rw [eq, Nat.add_mod] <;> simp');
 }
 lines.push('  apply bounded_rotated upper_in_normalized_period w adm translation (origin := '+o+') (period := '+m+')',
   '  · intro n hn','    apply List.mem_filter.mpr','    refine ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩, ?_⟩',
   '    apply List.all_eq_true.mpr','    intro p hp','    simp [wheel] at hp','    rcases hp with '+wheel.map(_=>'rfl').join(' | '));
 for(const p of wheel)lines.push('    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift'+p+' r'+p+'.isLt (missing'+p+' n hn))');
 lines.push('  · have checkBarrier : support.all (fun n => decide (n+'+k+' < '+o+'+'+m+')) = true := by decide +kernel',
   '    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)','', '#print axioms upper','');
 return lines.join('\n');
}

function render(row,att) {
 const list=xs=>'['+xs.join(',')+']';
 const tree=t=>t.b?'.bands '+list(t.b.map(([lo,hi,count])=>'('+lo+','+hi+','+count+')')):t.c!==undefined?'.cut '+t.c+' ('+tree(t.l)+') ('+tree(t.r)+')':'.residue '+t.p+' '+list(t.a.map(tree));
 const {gap:k,diameter:d,origin,period,primes,wheel}=row;
 const lines=[
  'import Component', '', '/-! Normalized finite upper bound and a globally admissible attaining tuple. -/', '',
  'namespace Fleet687.Component.Case'+k, 'open Fleet687.Component', 'set_option maxRecDepth 1000000','set_option maxHeartbeats 0','',
  'def wheel : List Nat := '+list(wheel), 'def primes : List Nat := '+list(primes),
  'def support : List Nat := ((List.range '+period+').map (fun i => '+origin+'+i)).filter',
  '  (fun n => wheel.all (fun p => n % p != 0))',
  'private def cert : Certificate := '+tree(row.cert),'',
  'theorem upper_in_normalized_period : Bounded primes '+k+' '+d+' support :=',
  '  sound (cert := cert) (fuel := '+row.counts.levels+') (by decide +kernel)', '',
  'private def tail : List Nat := '+list(att.points.slice(1)),
  'private def omitted : List Nat := '+list(att.absent), '',
  'theorem attainable : ∃ xs : List Nat, Walk '+k+' 0 xs ∧ '+d+' ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by',
  '  refine ⟨tail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩',
  '  exact avoidsOdd_of_check (d := '+d+') (omitted := omitted) (by decide +kernel)', '',
  '#print axioms upper_in_normalized_period', '#print axioms attainable', '',
  'end Fleet687.Component.Case'+k, ''];
 return lines.join('\n');
}

function independent(row, witness) {
  const {gap,diameter,primes,wheel,period,origin}=row;
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const support=[];
  for(let t=origin;t<origin+period;t++)if(gcd(t,period)===1)support.push(t);
  if(support.join()!==row.support.join())throw Error("normalized domain mismatch");
  if(support.at(-1)+gap>=origin+period)throw Error("barrier does not prevent wrapping");
  const counts={residue_nodes:0,arms:0,cuts:0,band_leaves:0,terminal_sites:0};
  function accept(cert,domain,fuel) {
    if(fuel<=0)throw Error("certificate fuel exhausted");
    if(cert.b) {
      counts.band_leaves++;counts.terminal_sites+=domain.length;
      let i=0,last;
      for(const [lo,hi,count] of cert.b) {
        const start=i;
        if(lo>hi||hi>lo+diameter||last!==undefined&&lo-last<=gap)throw Error("invalid diameter band");
        while(i<domain.length&&domain[i]<=hi){if(domain[i]<lo)throw Error("unassigned site");i++;}
        if(i-start!==count)throw Error("incorrect band population");
        last=hi;
      }
      if(i!==domain.length)throw Error("incomplete band cover");
    } else if(cert.c!==undefined) {
      counts.cuts++;const left=[],right=[];
      for(const n of domain) {
        if(n<=cert.c)left.push(n);else if(n>cert.c+gap)right.push(n);else throw Error("invalid gap cut");
      }
      accept(cert.l,left,fuel-1);accept(cert.r,right,fuel-1);
    } else {
      if(!primes.includes(cert.p)||cert.a.length!==cert.p)throw Error("invalid prime node");
      counts.residue_nodes++;counts.arms+=cert.p;
      for(let r=0;r<cert.p;r++)accept(cert.a[r],domain.filter(n=>n%cert.p!==r),fuel-1);
    }
  }
  accept(row.cert,support,row.counts.levels);
  const p=witness.points;
  if(!p.length||p[0]!==0||p.at(-1)!==diameter||p.slice(1).some((v,i)=>v<=p[i]||v-p[i]>gap))throw Error("invalid attaining walk");
  for(let q=3;q<=diameter+1;q+=2){if(witness.absent[q]>=q||p.some(n=>n%q===witness.absent[q]))throw Error("invalid omitted residue")}
  const coeff=wheel.map(q=>{let e=period/q;while(e%q!==1)e+=period/q;return e});
  const residueVectors=new Set();
  for(let v=0;v<period;v++){
    const excluded=wheel.map(q=>v%q);
    const translation=coeff.reduce((s,c,i)=>s+c*(wheel[i]-excluded[i]),(period-origin%period)%period);
    for(let i=0;i<wheel.length;i++)if((origin+translation+excluded[i])%wheel[i]!==0)throw Error("CRT shift failure");
    residueVectors.add(excluded.join(","));
  }
  if(residueVectors.size!==period)throw Error("incomplete CRT residue-vector coverage");
  return {...counts,crt_vectors:residueVectors.size,attainment_all_odd_moduli_through:diameter+1,attaining_cardinality:p.length};
}

function gitBlob(text) {
  const data = Buffer.from(text);
  return createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex");
}

function main() {
  const [arg, directory] = process.argv.slice(2);
  const gap = Number(arg);
  if (!Number.isInteger(gap) || gap < 1 || gap > 10 || !directory) {
    throw new Error("Usage: node export.mjs GAP OUTPUT_DIRECTORY");
  }
  const problem = solve(gap);
  const witness = attaining(problem);
  const review = independent(problem, witness);
  const prefix = render(problem, witness);
  const lean = prefix.replace("#print axioms upper_in_normalized_period", globalUpper(problem) + "\n#print axioms upper_in_normalized_period");
  const expected = JSON.parse(readFileSync(join(dirname(fileURLToPath(import.meta.url)), "manifest.json"), "utf8"));
  const row = expected.cases.find(q => q.gap === gap);
  if (JSON.stringify(review) !== JSON.stringify(row.independent)) throw new Error("Independent finite replay differs");
  if (!row || row.lean_blob !== gitBlob(lean) || row.lean_bytes !== Buffer.byteLength(lean)) {
    throw new Error("Generated Lean differs from the archived source digest");
  }
  mkdirSync(directory, {recursive:true});
  writeFileSync(join(directory, "Case" + gap + ".lean"), lean);
  process.stdout.write(JSON.stringify(row) + "\n");
}

main();
