'use strict';
function join(rows, bound) {
  const M = rows[0].patterns.length, H = rows[0].H;
  const count = Array(H + 1).fill(0), parts = [];
  let maximum = 0, best = null, visits = 0;
  rows.sort((a,b) => a.first-b.first);
  if (rows.length !== M) throw Error('incomplete row-two cover');
  for (const [i,r] of rows.entries()) {
    if (r.first !== i || r.last !== i+1 || r.K !== bound || r.H !== H || r.configs !== M**7 || JSON.stringify(r.patterns) !== JSON.stringify(rows[0].patterns)) throw Error('incompatible shard');
    if (r.high >= H || r.weightedSuccessfulPrefixes[r.high + 1] !== 0 || !(r.weightedSuccessfulPrefixes[r.high] > 0)) throw Error('open last layer');
    const w = r.best, raw = [1n, ...Array(r.high).fill(0n)];
    if (w.host.length !== r.high+1 || w.higher.length !== 8 || w.host[0] !== '+' || !w.higher.every(v=>v[0]===1 && v.length<=bound && v.every(t=>Math.abs(t)===1))) throw Error('invalid extremal signing');
    if (JSON.stringify(w.higher[0]) !== JSON.stringify(r.patterns[i])) throw Error('wrong row-two signing');
    let v = raw;
    for (let d=1; d<=9; d++) {
      const old=v; v=old.slice();
      for (let k=1;k*d<=r.high;k++) {
        const c=BigInt(d===1 ? (w.host[k]==='+'?1:-1) : w.higher[d-2][k%w.higher[d-2].length]);
        for (let t=k*d;t<=r.high;t++) v[t]+=c*old[t-k*d];
      }
    }
    if (v.some(t=>t < -1n || t > 1n)) throw Error('raw integer witness');
    if (r.high>maximum) { maximum=r.high; best={...w,coefficients:v.map(Number)}; }
    for (const [t,n] of r.weightedSuccessfulPrefixes.entries()) {
      count[t]+=n;if (!Number.isSafeInteger(count[t])) throw Error('count overflow');
    }
    visits+=r.visits;
    parts.push({secondRowIndex:i,maximum:r.high,configurations:r.configs,rawCoefficientsChecked:v.length});
  }
  if(count[0] !== M**8 || !Number.isSafeInteger(visits) || count.slice(1).reduce((a,b)=>a+b,0)!==visits || count[maximum+1]!==0) throw Error('bad totals');
  return {problem:'MO151173',maximumPeriod:bound,independentHigherRows:8,unrestrictedFirstRow:true,horizon:H,patternsPerHigherRow:M,configurations:count[0],maximumFlatDegree:maximum,firstUnavoidableUnshiftedDegree:maximum+1,maximumFlatShiftedDegree:maximum+9,weightedSuccessfulPrefixes:count.slice(0,maximum+2),visits,witness:best,parts,originalOfficialChecked:false};
}
module.exports={join};
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),k=Number(process.argv[2]),dir=process.argv[3];
 const inputs=fs.readdirSync(dir).filter(n=>/^\d+\.json$/.test(n)).map(n=>JSON.parse(fs.readFileSync(path.join(dir,n),'utf8')));
 console.log(JSON.stringify(join(inputs,k),null,2));
}
