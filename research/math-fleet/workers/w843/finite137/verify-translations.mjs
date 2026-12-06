import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {join} from "node:path";

function verifyTranslations(witness,plan,receipts) {
  const ps=[];
  for(let p=2;p<=witness.cutoff;p++){
    let prime=true;for(let q=2;q*q<=p;q++)if(p%q===0){prime=false;break}
    if(prime)ps.push(p);
  }
  const classes=new Map(receipts.map(r=>[r.label,r]));
  if(JSON.stringify(ps)!==JSON.stringify(witness.primes)||plan.length!==witness.length+1||plan.cutoff!==witness.cutoff||classes.size!==4)throw Error("input identity differs");
  const mod=(x,p)=>(x%p+p)%p;
  const audit=[];
  for(const mapping of plan.translations){
    const {source,target,sign,shift}=mapping;
    if(!classes.has(source)||classes.has(target)||![1,-1].includes(sign)||!Number.isSafeInteger(shift))throw Error("incorrect source/target");
    let safe=0, identities=0, excluded=0;
    const s=[0,+source[0],+source[1]],t=[0,+target[0],+target[1]];
    for(let k=0;k<3;k++)if(mod(sign*s[k]+shift,ps[k])!==t[k])throw Error("wrong fixed class");
    for(let n=1;n<=plan.length;n++){
      const fixed=ps.slice(0,3).some((p,k)=>mod(n,p)===s[k]);
      if(fixed){excluded++;continue}
      const m=sign*n+shift;
      if(m<1||m>plan.length||ps.slice(0,3).some((p,k)=>mod(m,p)===t[k]))throw Error("source survivor leaves target");
      safe++;
      for(const p of ps){
        const pulled=mod(sign*(mod(m,p)-shift),p);
        if(pulled!==mod(n,p))throw Error("incorrect lifted residue");
        identities++;
      }
    }
    for(const p of ps){
      const preimages=new Set(Array.from({length:p},(_,r)=>mod(sign*(r-shift),p)));
      if(preimages.size!==p)throw Error("nonbijective residue lift");
    }
    audit.push({...mapping,source_survivors:safe,source_fixed_covered:excluded,all_prime_site_identities:identities});
  }
  const counts={splits:0,leaves:0,arms:0,total_mass:0,least_margin:null,max_weight:0,deepest_split:0},covered=[];
  for(let b=0;b<3;b++)for(let c=0;c<5;c++){
    const id=String(b)+String(c),arrows=audit.filter(row=>row.target===id);
    if((classes.has(id)?1:0)+arrows.length!==1)throw Error("missing or repeated target phase "+id);
    const source=classes.get(arrows.length?arrows[0].source:id);
    if(source.length!==plan.length||source.cutoff!==plan.cutoff||source.proof.least_margin<=0||source.proof.leaves!==source.leaves)throw Error("invalid representative receipt");
    for(const k of ["splits","leaves","arms","total_mass"])counts[k]+=source.proof[k];
    counts.least_margin=Math.min(counts.least_margin??Infinity,source.proof.least_margin);
    for(const k of ["max_weight","deepest_split"])counts[k]=Math.max(counts[k],source.proof[k]);
    covered.push({phase:id,source:source.label,leaves:source.leaves});
  }
  return {cutoff:witness.cutoff,exact_Y:witness.length,uncoverable_length:plan.length,representatives:receipts.map(({label,bytes,sha256,leaves})=>({label,bytes,sha256,leaves})),covered,translations:audit,total_if_expanded:counts,origin:receipts[0].consecutive_units,lower_checked_interior_sites:witness.length,upper_scope:"All 15 parity-normalized residue profiles; every source survivor maps inside the target and pulls every prime residue back correctly. Counts are deduced under verified bijections; literal independent expanded replay is a separate check."};
}

const [root]=process.argv.slice(2);
const plan=JSON.parse(readFileSync(join(root,"alignment.json"))),witness=JSON.parse(readFileSync(join(root,"witness137.json")));
const receipts=plan.representatives.map(label=>{
  const receipt=JSON.parse(readFileSync(join(root,"receipts",label+".json"))),raw=readFileSync(join(root,"profiles",label+".json"));
  if(raw.length!==receipt.bytes||createHash("sha256").update(raw).digest("hex")!==receipt.sha256)throw Error("representative does not match receipt");
  return receipt;
});
console.log(JSON.stringify(verifyTranslations(witness,plan,receipts),null,2));
