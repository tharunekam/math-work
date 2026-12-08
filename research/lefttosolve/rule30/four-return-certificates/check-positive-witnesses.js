'use strict';
const fs=require('node:fs');
function oddWitness(hex,width) {
  let row=Array.from({length:width},(_,j)=>Number((BigInt('0x'+hex)>>BigInt(j))&1n));
  for(let j=0;2*j+1<width;j++){
    if(row[2*j+1])return j;
    row=row.map((v,i)=>v^((row[i-1]||0)|(row[i-2]||0)));
  }
  return null;
}
function analyze(rankData,short,long) {
  const R=rankData.geometry.phases,P=rankData.geometry.period;
  const cache=new Map,shortMap=new Map(short.samples.map(s=>[s.time,s]));
  for(const s of short.samples) {
    cache.set(s.time,{time:s.time,witness:oddWitness(s.frontHex,88),width:88});
  }
  for(const s of long.samples){
    const width=long.width,f=oddWitness(s.state,width);
    if(f!==s.firstWhiteFailure)throw Error('scalar cell check at '+s.time);
    const lo=shortMap.get(s.time);
    if(lo&&((BigInt('0x'+s.state)&((1n<<88n)-1n))!==BigInt('0x'+lo.frontHex)))
      throw Error('physical front states disagree at '+s.time);
    cache.set(s.time,{time:s.time,witness:f,width});
  }
  const first=R.filter(n=>n!==0&&n!==4).map(m=>cache.get(m)||{time:m,witness:null,width:0});
  const next=first.find(x=>x.witness===null);
  const nextUntested=next?next.time:P;
  const black87=R.filter(m=>{const x=cache.get(m);return x&&x.witness===43;});
  const eligible38=[...R.filter(x=>!black87.includes(x)),...R.map(n=>n+P)].sort((a,b)=>a-b);
  const r41special=cache.get(30643585028);
  if(!r41special||r41special.witness!==47)throw Error('site 95 required');
  // On this residue all earlier tested odd sites through 93 are white.
  // R38→R41 has eight lifts and two perfect halving gates at r=39,40.
  const surviving41=eligible38.length*2-1;
  return {rank37_phases:R,observed_first_failures:first,
    first_remaining_half_size_at_or_after_five:nextUntested,
    only_positive_agreement_is_eight_through:2*nextUntested-1,
    black_site_87_mod_2_to_38:black87,remaining_upper_phase_list_at_38:eligible38,
    black_site_95_mod_2_to_41:r41special.time,remaining_full_period_41_upper:surviving41,
    upper_density_numerator:surviving41,upper_density_power_of_two_denominator:49};
}
if(require.main===module){
  const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
  const [ph,forward,wide]=process.argv.slice(2);
  console.log(JSON.stringify(analyze(read(ph),read(forward),read(wide)),null,2));
}
