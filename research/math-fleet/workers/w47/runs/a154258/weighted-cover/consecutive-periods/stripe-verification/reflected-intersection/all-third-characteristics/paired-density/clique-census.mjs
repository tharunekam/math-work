import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';

const S=1n<<60n;
const clip=S/8n;
// Each provider may omit residues whose proven upper charge is at most clip.
// Promote all omitted residues to clip, exactly as the underlying count does.
function completeHistogram(field,k,s,threshold) {
  const bins=new Map(); let represented=0;
  for (const [raw,m] of field.provider(k,s)) {
    const value=BigInt(raw);
    if(!Number.isSafeInteger(m)||m<=0)throw Error('invalid count');
    if(value<=threshold)continue;
    bins.set(value,(bins.get(value)??0)+m);
    represented+=m;
  }
  assert(represented<=field.p);
  if(represented<field.p)bins.set(threshold,field.p-represented);
  return bins;
}
function maximumProvider(A,B,threshold){
  const p=A.p*B.p;
  assert(Number.isSafeInteger(p));
  return {p,provider(k,s) {
    const a=completeHistogram(A,k,s,threshold),b=completeHistogram(B,k,s,threshold);
    const values=[...new Set([...a.keys(),...b.keys()])].sort((x,y)=>x<y?-1:x>y?1:0);
    let l=0,r=0,prev=0;
    const out=[];
    for(const v of values) {
      l+=a.get(v)??0; r+=b.get(v)??0;
      const next=l*r;
      if(v>threshold&&next>prev)out.push([v,next-prev]);
      prev=next;
    }
    assert.equal(prev,p);
    return out;
  }};
}
function test(count) {
  const charges=[[16,17,99],[52,53,62,11,63],[13,14,30,16,77,15,28],[30,31,32,52,53,54,22,55,62,73,29],[11,12,16,21,24,19,31,32,33,30,29,28,14]];
  const v=charges.map(q=>q.map(x=>BigInt(x)*S/100n));
  const tables=v.map(row=>({p:row.length,provider(){return row.filter(x=>x>clip).map(x=>[x,1]);}}));
  const grouped=maximumProvider(tables[0],tables[1],clip);
  const counted=count([grouped,...tables.slice(2)],Array.from({length:2},()=>Array(483).fill(String(clip))));
  let good=0n;
  for(const a of v[0])for(const b of v[1])for(const c of v[2])for(const d of v[3])for(const e of v[4]){
    const f=x=>[x,c,d,e,clip,clip,clip].sort((u,w)=>u>w?-1:u<w?1:0).slice(0,3).reduce((u,w)=>u+w,0n);
    if(f(a)<S&&f(b)<S)good++;
  }
  assert(counted.by_binary_signature.every(row=>row.every(c=>BigInt(c)===good)));
  const groupedThree=maximumProvider(grouped,tables[2],clip);
  const c3=count([groupedThree,...tables.slice(3)],Array.from({length:2},()=>Array(483).fill(String(clip))));
  let good3=0n;
  for(const a of v[0])for(const b of v[1])for(const c of v[2])for(const d of v[3])for(const e of v[4]){
    const f=x=>[x,d,e,clip,clip,clip].sort((u,w)=>u>w?-1:u<w?1:0).slice(0,3).reduce((u,w)=>u+w,0n);
    if(f(a)<S&&f(b)<S&&f(c)<S)good3++;
  }
  assert(c3.by_binary_signature.every(row=>row.every(c=>BigInt(c)===good3)));
  return {test_moduli:tables.map(t=>t.p),pair_direct_count:String(good),clique_direct_count:String(good3),sample_count:String(tables.reduce((p,t)=>p*BigInt(t.p),1n))};
}
const [input,histPath,oldCore,outFile]=process.argv.slice(2);
const data=JSON.parse(readFileSync(input));
const code=data.raresrc.slice(data.raresrc.indexOf('\nfunction extraProviders'),data.raresrc.indexOf('\nfunction tailCharges'));
const [extra,count]=new Function(code+';return [extraProviders,countThree]')();
const directCheck=test(count);
if(histPath==='--test') { console.log(JSON.stringify(directCheck)); process.exit(0); }
const fields=data.nine.map(p=>{
  const h=JSON.parse(readFileSync(histPath+'/hist-'+p+'.json'));
  return {p:Number(p),provider:(k,s)=>h[k][s].map(([v,m])=>[BigInt(v),m])};
});
const members=[41,107,2521];
const candidateFields=members.map(p=>fields.find(t=>t.p===p));
assert(candidateFields.every(Boolean));
const joint=candidateFields.reduce((a,b)=>maximumProvider(a,b,clip));
const tables=[joint,...fields.filter(t=>!members.includes(t.p)),...extra(data.expanded,data.x[1],data.x[7],data.x[4])];
const core=count(tables,Array.from({length:2},()=>Array(483).fill(String(clip))));
const original=JSON.parse(readFileSync(oldCore));
assert.equal(original.measure_denominator_per_parity,core.measure_denominator_per_parity);
const masses=[0n,0n],discounts=[],increases=[0,0],gain=[0n,0n];
for(let k=0;k<2;k++) {
  const row=[];
  for(let j=0;j<483;j++){
    const n=BigInt(core.by_binary_signature[k][j]),old=BigInt(original.by_binary_signature[k][j]);
    assert(n>=old);
    if(n>old)increases[k]++;
    const b=BigInt(data.x[7].dyadic_survival[k])+BigInt(data.x[4].binary_prefix_lower[k][j]-1112)*S/4096n;
    let discount=0n;
    for(const tail of data.tail){
      if(8n*BigInt(tail.cap[k])<=S)continue;
      const numerator=8n*S*S/(b*BigInt(tail.odd)),minimum=BigInt(tail.bound)+1n;
      discount+=(BigInt(tail.slots)*numerator*S+minimum-1n)/minimum;
    }
    assert(discount<S);
    masses[k]+=n*(S-discount);gain[k]+=(n-old)*(S-discount);
    row.push(String(discount));
  }
  discounts.push(row);
}
const den=BigInt(core.measure_denominator_per_parity)*S;
writeFileSync(outFile,JSON.stringify({scale:String(S),incompatible_fields:members,small_test:directCheck,field_moduli:core.field_moduli,denominator_per_parity:String(den),per_parity:masses.map(String),total_numerator:String(masses[0]+masses[1]),total_denominator:String(2n*den),improved_signature_counts:increases,weighted_gain_per_parity:gain.map(String),certified_signature_counts:core.by_binary_signature,tail_discounts:discounts})+'\n');
