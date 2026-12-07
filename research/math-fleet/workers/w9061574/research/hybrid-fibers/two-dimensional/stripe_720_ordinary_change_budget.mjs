import { pathToFileURL } from "node:url";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { least, pow, primary, linePairs } from "./stripe_720_whole_plane.mjs";
import { file, gcd, rosterDigest } from "./stripe_720_full_fresh2520.mjs";

const rawArgs=process.argv.slice(2);
const checkOrders=rawArgs.includes("--orders");
const checkCore=rawArgs.includes("--core");
const args=rawArgs.filter(a=>a!=="--orders" && a!=="--core");
assert(args.length===1 || args.length===2,"Pass ordinary export and optionally one period.");
const expected=file("stripe-720-ordinary-change-budget.json");
const obstruction=file("stripe-720-full-progression-obstruction.json");
const old=file("stripe-720-full-fresh2520.json");
const rows=JSON.parse(readFileSync(args[0],"utf8"));
assert.equal(rosterDigest([...rows].sort((a,b)=>a[0]-b[0])),old.ordinary_prefix_sha256);
const extension=file("cell-4011-720-third-mod11.json").stages.slice(0,obstruction.stage_count)
  .flatMap(s=>s.rows);
assert.equal(rosterDigest(extension),obstruction.ordinary_extension_sha256);
rows.push(...file("stripe-720-cross-cell-134.json").rows,...extension);
assert.equal(rows.length,expected.ordinary_count);
const known=new Set(rows.map(r=>r[0]));
assert.equal(known.size,rows.length);
assert.deepEqual(primary,expected.ordinary_coordinates);

function freshOrdinary() {
  const fresh=[];
  for(let p=5;p<=expected.prime_cutoff;p+=2){
    if(least[p]!==p || known.has(p))continue;
    let e=p-1,remaining=p-1;
    while(remaining>1){
      const q=least[remaining];
      while(remaining%q===0)remaining/=q;
      while(e%q===0 && pow(2,e/q,p)===1 && pow(3,e/q,p)===1)e/=q;
    }
    let rough=e;
    for(const q of primary)while(rough%q===0)rough/=q;
    if(rough===1)fresh.push([p,e]);
  }
  return fresh;
}

const Q=2**32;
function coarseWeights(T,rows) {
  const weight=new Float64Array(T*T),signatures=new Map();
  assert(Number.isSafeInteger(rows.length*Q));
  for(const [p,e,a,b,c] of rows){
    const h=gcd(e,T),A=a%h,B=b%h,C=c%h,key=[h,A,B,C].join(",");
    if(!signatures.has(key)) signatures.set(key,[h,A,B,C,0]);
    signatures.get(key)[4]+=Math.floor((Q+e/h-1)/(e/h));
  }
  for(const [h,a,b,c,mass] of signatures.values())
    linePairs(T,h,a,b,c,(k,l,i)=>weight[i]+=mass);

  return weight;
}

function residualWeights(T,rows) {
  const N=T*T,weight=coarseWeights(T,rows);
  const fixed=primary.filter(q=>q!==2 && T%q===0);
  const remaining=primary.filter(q=>q!==2 && T%q!==0);
  const gridCost=remaining.reduce((s,q)=>s+Math.floor((Q+q*q-1)/(q*q)),0);
  const denominator=BigInt(Q)*BigInt(N);
  let total=0n,positive=0;
  for(let k=0;k<T;k++){
    let marginal=0;
    for(let l=0;l<T;l++){
      const i=k*T+l;
      if(k%4===2 && l%4===0 || fixed.some(q=>k%q===0 && l%q===0)){
        weight[i]=0;
        continue;
      }
      weight[i]=Math.max(0,Q-weight[i]-gridCost);
      marginal+=weight[i];
      if(weight[i]>0)positive++;
    }
    assert(Number.isSafeInteger(marginal));total+=BigInt(marginal);
  }
  return {weight,gridCost,denominator,total,positive};
}

function changeBudget(T,rows,fresh,cutoff) {
  const {weight,gridCost,denominator,total,positive}=residualWeights(T,rows);
  const S=2n**64n,freshBound=fresh.reduce((s,[p,e])=>s+(S+BigInt(e)-1n)/BigInt(e),0n);
  const losses=[];let tail=0;
  for(const [p,e,a,b] of rows){
    if(e>cutoff){tail++;continue;}
    const h=gcd(e,T),cap=Math.floor((Q+e/h-1)/(e/h)),bins=new Float64Array(h);
    for(let k=0;k<T;k++){
      let phase=(a%h)*(k%h)%h,step=b%h;
      for(let l=0;l<T;l++){
        const v=weight[k*T+l];if(v)bins[phase]+=Math.min(v,cap);
        phase+=step;if(phase>=h)phase-=h;
      }
    }
    let peak=0;for(const v of bins){assert(Number.isSafeInteger(v));peak=Math.max(peak,v);}
    losses.push([p,e,BigInt(peak)]);
  }
  const scanned=losses.length,limit=(denominator+BigInt(cutoff))/(BigInt(cutoff)+1n);
  for(let i=0;i<tail;i++)losses.push([0,cutoff+1,limit]);
  losses.sort((a,b)=>a[2]>b[2]?-1:a[2]<b[2]?1:0);
  let changed=0,spent=0n;
  for(const [,e,cost] of losses){
    const next=spent+cost;
    if((total-next)*S<=freshBound*denominator)break;
    changed++;spent=next;
  }
  const margin=(total-spent)*S-freshBound*denominator,den=denominator*S,d=gcd(margin,den);
  return {T,cutoff,low_surviving_cells:positive,grid_cost_ceil:gridCost,
    initial_survivor_num:String(total),tile_den:String(denominator),
    fresh_count:fresh.length,fresh_dyadic64:String(freshBound),existing_scanned:scanned,
    tail_count:tail,tail_loss_ceiling:String(limit),changes_tolerated:changed,minimum_changes:changed+1,
    worst:losses.slice(0,changed+2).map(([p,e,w])=>[p,e,String(w)]),
    margin:[String(margin/d),String(den/d)]};
}

function auditOrders(rows,fresh,expected) {
  const cap=expected.limit;
  const old=rows.filter(r=>r[1]<=cap).map(([p,e])=>[p,e]);
  const added=fresh.filter(([,e])=>e<=cap);
  const table=[];let first=null,large=0;
  function remove(value,e,roster){
    for(const [p,h] of roster)if(e%h===0){
      const P=BigInt(p);
      while(value%P===0n)value/=P;
    }
    return value;
  }
  for(let e=1;e<=cap;e++){
    let rough=e;for(const q of primary)while(rough%q===0)rough/=q;
    if(rough!==1)continue;
    const power=BigInt(e),common=gcd((1n<<power)-1n,3n**power-1n);
    const afterOld=remove(common,e,old);
    if(!first && afterOld!==1n)first=[e,String(afterOld)];
    const afterAll=remove(afterOld,e,added);
    if(afterAll!==1n)large++;
    table.push([e,String(afterAll)]);
  }
  assert.deepEqual(first,[expected.first_unassigned_order,expected.first_unassigned_factor]);
  assert.equal(table.length,expected.eligible_exponents);
  assert.equal(large,expected.unmatched_after_free_primes);
  assert.equal(large,0);
  assert.equal(rosterDigest(table),expected.cofactor_table_sha256);
  return first[0];
}

const fresh=freshOrdinary();
assert.equal(rosterDigest(fresh),expected.fresh_image_orders_sha256);
assert.equal(Math.min(...fresh.map(r=>r[0])),expected.minimum_fresh_prime);
assert.equal(Math.min(...fresh.map(r=>r[1])),expected.minimum_fresh_order);
const T=args.length===2?Number(args[1]):2520, saved=expected.covered_by_current_roster.find(r=>r.T===T);
assert(saved);
const direct=import.meta.url===pathToFileURL(process.argv[1]).href;
if(direct){
assert.deepEqual(changeBudget(T,rows,fresh,saved.cutoff),saved);
console.log("Even adding every one of",fresh.length,"new ordinary-image primes through",
    expected.prime_cutoff,"and changing any",saved.changes_tolerated,
    "existing phases leaves positive low share",saved.margin.join("/"));

if(checkOrders){
  assert.equal(T,2520);
  const audit=expected.ordinary_order_audit,first=auditOrders(rows,fresh,audit);
  const S=2n**64n,total=BigInt(saved.initial_survivor_num),den=BigInt(saved.tile_den),
    freshBound=BigInt(saved.fresh_dyadic64),min=BigInt(audit.limit+1);
  const ceil=(n,d)=>(n+d-1n)/d;
  assert.equal(Number(ceil(BigInt(first)*total,den)),audit.required_without_small_primes);
  assert.equal(Number(ceil(min*(total*S-den*freshBound),den*S)),audit.required_greater_than_five_million);
  assert.equal(Number(ceil(min*BigInt(saved.margin[0]),BigInt(saved.margin[1]))),
    audit.required_greater_than_five_million_after_two_changes);
  console.log("Exhaustive integer gcds for",audit.eligible_exponents,"ordinary-smooth orders through",audit.limit,
    "leave no additional prime, with required larger-prime counts",audit.required_greater_than_five_million,
    "or",audit.required_greater_than_five_million_after_two_changes,"after two old phase changes.");
}

}

function unrestrictedTail(T,rows,fresh,cutoff){
  const fixed=rows.filter(r=>r[1]<=cutoff),dynamic=rows.filter(r=>r[1]>cutoff);
  const {total,denominator}=residualWeights(T,fixed),S=2n**64n;
  const mass=entries=>entries.reduce((s,[p,e])=>s+(S+BigInt(e)-1n)/BigInt(e),0n);
  const tail=mass(dynamic);
  const n=total*S-(tail+mass(fresh))*denominator;
  const d=denominator*S,g=gcd(n<0n?-n:n,d);
  return {cutoff,fixed:fixed.length,dynamic:dynamic.length,raw:String(total),tail_units:String(tail),
    margin:[String(n/g),String(d/g)]};
}

function independentGridTranslations(T,rows){
  const weight=coarseWeights(T,rows),fixed=[4,...primary.slice(1)].filter(q=>T%q===0);
  const rest=[4,...primary.slice(1)].filter(q=>T%q!==0);
  const bins=fixed.map(q=>new Float64Array(q*q));
  const cost=rest.reduce((s,q)=>s+Math.floor((Q+q*q-1)/(q*q)),0);
  let total=0n;
  for(let k=0;k<T;k++){
    let marginal=0;
    for(let l=0;l<T;l++){
      const v=Math.max(0,Q-weight[k*T+l]-cost);
      if(v===0)continue;
      marginal+=v;
      for(let j=0;j<fixed.length;j++){
        const q=fixed[j];bins[j][k%q*q+l%q]+=v;
      }
    }
    assert(Number.isSafeInteger(marginal));total+=BigInt(marginal);
  }
  let remaining=total;
  const maxima=fixed.map((q,j)=>{
    for(const v of bins[j])assert(Number.isSafeInteger(v));
    const high=Math.max(...bins[j]),i=bins[j].indexOf(high);
    remaining-=BigInt(high);
    return [q,i,String(BigInt(high))];
  });
  const d=BigInt(Q)*BigInt(T*T),g=gcd(remaining,d);
  return {T,rows:rows.length,raw:String(total),missing:[String(remaining/g),String(d/g)],
    maxima,other_grid_cap:cost};
}
if(direct && checkCore){
  const translated=expected.translated.find(r=>r.T===T);
  assert.deepEqual(independentGridTranslations(T,rows),translated);
  console.log("After any common invertible affine change and independent grid translations,",
    "low share at least",translated.missing.join("/"),"survives before optional new primes.");
  if(T===2520)for(const r of expected.unrestricted_tail) {
    assert.deepEqual(unrestrictedTail(T,rows,fresh,r.cutoff),r);
    console.log("Preserving",r.fixed,"initial phases, with all later phases arbitrary:",r.margin.join("/"));
  }
}

export { rows, fresh, residualWeights };
