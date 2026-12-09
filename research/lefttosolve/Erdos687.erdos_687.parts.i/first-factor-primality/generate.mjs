import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

function generatePratt(certificates, required) {
  function bits(n) {return '['+n.toString(2).split('').reverse().map(x=>x==='1'?'true':'false').join(',')+']';}
  function power(a,n,p) {
    let x=1n; for (;n;n>>=1n,a=a*a%p) if(n&1n)x=x*a%p; return x;
  }
  const small=new Set(), needed=new Set();
  function collect(value) {
    const number=String(value);
    if(needed.has(number)||small.has(number))return;
    if(BigInt(number)<=100000n){small.add(number);return;}
    const node=certificates[number]; if(!node)throw Error('Missing proof of '+number);
    const p=BigInt(number),a=BigInt(node.witness);let product=1n;
    for(const [q,e] of node.factors){if(!Number.isInteger(e)||e<=0||BigInt(q)>=p)throw Error('bad factor');product*=BigInt(q)**BigInt(e);collect(q);if(power(a,(p-1n)/BigInt(q),p)===1n)throw Error('bad primitive-root divisor test');}
    if(product!==p-1n||power(a,p-1n,p)!==1n)throw Error('bad Fermat or factorization');
    needed.add(number);
  }
  required.forEach(collect);
  const asc=ss=>[...ss].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  const out=['import W388Pratt','', 'namespace W388.Pratt.Certificates','set_option maxRecDepth 16384','set_option maxHeartbeats 0',''];
  for(const n of asc(small)){
    const p=Number(n);for(let d=2;d*d<=p;d++)if(p%d===0)throw Error('composite trial divisor '+n);if(p<2)throw Error('small nonprime');
    out.push('theorem prime_'+n+' : Nat.Prime '+n+' := by norm_num1','');
  }
  let tests=0;
  for(const n of asc(needed)){
    const {witness:g,factors}=certificates[n], order=BigInt(n)-1n;
    out.push('theorem prime_'+n+' : Nat.Prime '+n+' := by',
      '  let excludes : ℕ → Prop := fun q => ('+g+' : ZMod '+n+') ^ (('+n+' - 1) / q) ≠ 1',
      '  have one : ('+g+' : ZMod '+n+') ^ ('+n+' - 1) = 1 :=',
      '    power_one (a := '+g+') '+bits(order)+' rfl (by decide +kernel)');
    const names=[];
    for(const [q,e]of factors){
      out.push('  have at_'+q+' : excludes '+q+' :=',
        '    power_ne_one (a := '+g+') '+bits(order/BigInt(q))+' rfl (by decide +kernel)',
        '  have factors_'+q+' : OnPrimeDivisors ('+q+' ^ '+e+') excludes := on_power prime_'+q+' at_'+q);
      names.push(['('+q+' ^ '+e+')','factors_'+q]);tests++;
    }
    let [product,proof]=names.pop();
    while(names.length){let [m,prior]=names.pop();proof='(on_product (a := '+m+') (b := '+product+') '+prior+' '+proof+')';product='('+m+' * '+product+')';}
    out.push('  have covered : OnPrimeDivisors '+product+' excludes := '+proof,
      '  exact lucas_primality '+n+' ('+g+' : ZMod '+n+') one covered','');
  }
  const listed=asc(new Set(required.map(String)));const expr='['+listed.join(',')+']';
  out.push('def requiredFactors : List ℕ := '+expr,'');
  out.push('theorem certified_factors : ∀ q ∈ requiredFactors, Nat.Prime q := by',
    '  intro q hq','  simp only [requiredFactors, List.mem_cons, List.not_mem_nil, or_false] at hq',
    '  rcases hq with '+listed.map(()=> 'rfl').join(' | '));
  for(const n of listed)out.push('  · exact prime_'+n);
  out.push('','#print axioms certified_factors','end W388.Pratt.Certificates','');
  return {source:out.join('\n'),large:needed.size,small:small.size,tests,required:listed.length};
}
const data=JSON.parse(readFileSync(new URL('certificates.json',import.meta.url)));
const result=generatePratt(data.certificates,data.required);
if(result.large!==106 || result.tests!==433 || result.required!==93) throw Error('Unexpected certificate inventory');
if(!process.argv[2]) throw Error('Specify an output path for Certificates.lean');
writeFileSync(process.argv[2],result.source);
const digest=createHash('sha256').update(result.source).digest('hex');
console.log(JSON.stringify({sha256:digest,recursiveCertificates:result.large,smallPrimes:result.small,modularNonidentityChecks:result.tests,requiredFactors:result.required}));