'use strict';
const {chain,primesUpTo}=require('./search-orders');
const {curveStep}=require('./points');
const {hilbert}=require('./class-curves');
function generate(roots){
  const small=primesUpTo(50000),classes=new Map(),out={};
  for(const value of roots){
    const n=BigInt(value),steps=chain(n,small,8000);
    if(!steps)throw Error('no descent for '+n);
    const rows=steps.map(opt=>{
      if(!classes.has(opt.d))classes.set(opt.d,hilbert(opt.d));
      return curveStep(opt,classes.get(opt.d));
    });
    out[String(n)]=rows.length?rows:n;
  }
  return JSON.stringify(out,(_,x)=>typeof x==='bigint'?String(x):x,2);
}
module.exports={generate};
if(require.main===module) console.log(generate(process.argv.length>2?process.argv.slice(2):Object.keys(require('./certificates.json'))));
