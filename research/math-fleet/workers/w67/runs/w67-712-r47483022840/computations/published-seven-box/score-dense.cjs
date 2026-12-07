'use strict';
const {census}=require('./dense.cjs');
const {feature}=require('./score-multipartite.cjs');
const {scorer:fast}=require('./fast-price.cjs');
const {parseExact,scorer:ordered,controls}=require('./price.cjs');
function score(cert,E,records){
  const f=fast(cert),liter=ordered(cert),rep=controls(cert,f),profiles={},N=BigInt(cert.bound_numerator_unreduced);
  let marked=0,rechecks=0;
  for(const [mask,e,ties,weight] of records){if(e!==E)continue;const v=f(mask).total;
    if(v>N)throw Error('exceeds published headline');
    if(marked++%211===0){if(liter(mask).total!==v)throw Error('exact ordered check failed');rechecks++}
    const shape=feature(mask),k=[e,...shape].join(','),r=profiles[k]||{maximum:null,witness:null,count_times_420:0};
    r.count_times_420+=7*weight*(420/ties);
    if(r.maximum===null||BigInt(r.maximum)<v){r.maximum=String(v);r.witness=mask}
    profiles[k]=r;
  }
  let labelled=0;
  for(const p of Object.values(profiles)){if(p.count_times_420%420)throw Error('marked total is not divisible');p.labelled=p.count_times_420/420;labelled+=p.labelled;delete p.count_times_420}
  return {revision:'28b83b6f215cb886d2abdc89b33fdae3f17a7e3f',E,marked,labelled,published_control_graphs:rep,independent_ordered_checks:rechecks,profiles};
}
module.exports={score};
if(require.main===module){
  const fs=require('node:fs'),crypto=require('node:crypto'),raw=fs.readFileSync(process.argv[2]),E=Number(process.argv[3]);
  if(crypto.createHash('sha256').update(raw).digest('hex')!=='36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625')throw Error('invalid pinned certificate');
  console.log(JSON.stringify(score(parseExact(raw.toString('utf8')),E,census(E).rows),null,2));
}
