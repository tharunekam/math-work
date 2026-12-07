'use strict';
const {census}=require('./dense.cjs');
const {feature}=require('./score-multipartite.cjs');
const {scorer:fast}=require('./fast-price.cjs');
const {parseExact,scorer:ordered,controls}=require('./price.cjs');
function part(cert,E,rows,start,end){
  const f=fast(cert),p=ordered(cert),release=controls(cert,f),profiles={},N=BigInt(cert.bound_numerator_unreduced);
  if(start<0||start>=end||end>rows.length)throw Error('invalid range');
  let rechecks=0;
  for(let i=start;i<end;i++){const [m,e,ties,w]=rows[i];
    if(e!==E)throw Error('wrong edge slice');const v=f(m).total;
    if(v>N)throw Error('exceeds released bound');
    if(i%211===0||i===start){if(p(m).total!==v)throw Error('ordered price mismatch');rechecks++}
    const k=[e,...feature(m)].join(','),r=profiles[k]||{maximum:null,witness:null,mass420:0};
    r.mass420+=7*w*(420/ties);
    if(r.maximum===null||BigInt(r.maximum)<v){r.maximum=String(v);r.witness=m}
    profiles[k]=r;
  }
  return {revision:'28b83b6f215cb886d2abdc89b33fdae3f17a7e3f',E,start,end,total:rows.length,release,ordered:rechecks,profiles};
}
function combine(inputs,expected){
  const list=inputs.slice().sort((a,b)=>a.start-b.start),E=list[0].E,total=list[0].total,profiles={};let cursor=0,ordered=0;
  for(const s of list){if(s.E!==E||s.total!==total||s.start!==cursor||s.end<=s.start||s.release!==6)throw Error('shard provenance mismatch');
    cursor=s.end;ordered+=s.ordered;for(const [k,r] of Object.entries(s.profiles)){
      const o=profiles[k]||{maximum:null,witness:null,mass420:0};o.mass420+=r.mass420;
      if(o.maximum===null||BigInt(o.maximum)<BigInt(r.maximum)){o.maximum=r.maximum;o.witness=r.witness}profiles[k]=o;
    }
  }
  if(cursor!==total)throw Error('incomplete coverage');let labelled=0;
  for(const r of Object.values(profiles)){if(r.mass420%420)throw Error('nonintegral multiplicity');r.labelled=r.mass420/420;labelled+=r.labelled;delete r.mass420}
  if(labelled!==expected)throw Error('labelled reference mismatch');
  return {revision:list[0].revision,E,marked:total,labelled,published_control_graphs:6,independent_ordered_checks:ordered,shards:list.length,profiles};
}
module.exports={part,combine};
if(require.main===module){
  const fs=require('node:fs'),crypto=require('node:crypto'),raw=fs.readFileSync(process.argv[2]),E=Number(process.argv[3]),s=Number(process.argv[4]),t=Number(process.argv[5]);
  if(crypto.createHash('sha256').update(raw).digest('hex')!=='36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625')throw Error('release hash');
  const rows=census(E).rows.filter(z=>z[1]===E);
  console.log(JSON.stringify(part(parseExact(raw.toString('utf8')),E,rows,s,Math.min(t,rows.length)),null,2));
}
