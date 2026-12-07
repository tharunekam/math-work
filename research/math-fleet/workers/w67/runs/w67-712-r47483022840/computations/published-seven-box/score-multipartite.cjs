'use strict';
const {partitions,required,census}=require('./multipartite.cjs');
const {parseExact,scorer:ordered,controls}=require('./price.cjs');
const {scorer:fast}=require('./fast-price.cjs');
const dimensions=[[3,2,2],[1,3,3],[1,2,4],[1,1,5]];
const patterns=dimensions.map(s=>partitions(s).map(p=>BigInt(required(p))));
const full=dimensions.map((_,i)=>patterns[i].length);
function feature(mask){
  const m=BigInt(mask);
  return patterns.map(ps=>ps.reduce((n,p)=>n+Number((m&p)===p),0));
}
function update(table,key,num,mask,weight){
  const row=table[key]||{labelled_marked:0,orbit_count:0,maximum:null,witness:null};
  row.labelled_marked+=weight;row.orbit_count++;
  if(row.maximum===null||BigInt(row.maximum)<num){row.maximum=String(num);row.witness=mask}
  table[key]=row;
}
function score(cert,j,precomputed=null){
  const input=precomputed||census(dimensions[j]),price=fast(cert),literal=ordered(cert);
  const releaseControls=controls(cert,price),profiles={},edgeProfiles={},N=BigInt(cert.bound_numerator_unreduced);
  let checkCount=0;
  for(const [i,[mask,w]] of input.rows.entries()){
    const num=price(mask).total;if(num>N)throw Error('exceeds published maximum');
    if(i%211===0||i===input.rows.length-1){if(literal(mask).total!==num)throw Error('independent ordered pricing '+mask);checkCount++}
    const f=feature(mask);if(!f[j])throw Error('missing specified box');
    const e=mask.toString(2).replace(/0/g,'').length;
    update(profiles,f.join(','),num,mask,w);update(edgeProfiles,[e,...f].join(','),num,mask,w);
  }
  for(const [k,r] of Object.entries(profiles)){
    const b=Number(k.split(',')[j]);r.labelled_unmarked=r.labelled_marked*full[j]/b;
    if(!Number.isSafeInteger(r.labelled_unmarked))throw Error('nonintegral unmarking');
  }
  return {source:'28b83b6f215cb886d2abdc89b33fdae3f17a7e3f',shape:dimensions[j],j,partitions:full[j],admissible:input.valid,
    candidates:input.candidates,marked:input.rows.length,group:input.group,releaseControls,ordered_regressions:checkCount,profiles,edgeProfiles};
}
module.exports={dimensions,patterns,full,feature,score};
if(require.main===module){
  const fs=require('node:fs'),crypto=require('node:crypto');
  const raw=fs.readFileSync(process.argv[2]),j=Number(process.argv[3]);
  if(crypto.createHash('sha256').update(raw).digest('hex')!=='36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625')throw Error('certificate SHA256');
  if(!Number.isInteger(j)||j<0||j>3)throw Error('shape required: 0 through 3');
  console.log(JSON.stringify(score(parseExact(raw.toString('utf8')),j),null,2));
}
