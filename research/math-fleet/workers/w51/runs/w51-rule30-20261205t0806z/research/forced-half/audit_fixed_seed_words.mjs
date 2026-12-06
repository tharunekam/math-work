import {zeroPeriodCensus} from './word_census.mjs';

const cases=[];
for(let p=1;p<=25;p++)cases.push(zeroPeriodCensus(p,0,512));
for(let n=1;n<8;n++)for(let p=1;p<=16;p++)cases.push(zeroPeriodCensus(p,n,512));
const independent={direct_cases:0,matched_histograms:0,verified_extremizers:0,physics_updates:0};
function direct(p,z,seed){
  let x=BigInt(seed);
  for(let t=0;t<512;t++) {
    const w=(z>>>(t%p))&1;
    if(w&&Number(x&1n)===((z>>>((t+1)%p))&1))return t;
    x=(x>>1n)^(x|(2n*x+BigInt(w)));independent.physics_updates++;
  }
  throw Error("direct witness exceeds horizon");
}
for(const row of cases) {
  if(row.unresolved)throw Error("unresolved word");
  if(row.p<=12){
    const hist={};
    for(let z=1;z<2**row.p;z++){
      const age=direct(row.p,z,row.seed);hist[age]=(hist[age]||0)+1;independent.direct_cases++;
    }
    if(JSON.stringify(hist)!==JSON.stringify(row.hist))throw Error("direct histogram disagrees with pruned tree");
    independent.matched_histograms++;
  }
  if(direct(row.p,Number.parseInt(row.first_record_hex,16),row.seed)!==row.latest_hit)throw Error("nonextremal record word");
  independent.verified_extremizers++;
}
console.log(JSON.stringify({cases,independent},null,2));
