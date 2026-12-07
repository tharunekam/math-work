// Verify exact per-case outcomes and the preserved native stdout checksum.
const fs=require('node:fs'),crypto=require('node:crypto');
const fsizes=[1944,486,972,1944,486,486,972,486,1944,1944,972,972,972,486,486,486,1944];
const raw=fs.readFileSync(process.argv[2]);
const lines=raw.toString('utf8').trimEnd().split('\n');
let cursor=0,orbits=0,visits=0,largest=0;
for(let m=0;m<fsizes.length;m++)for(let j=0;j<fsizes[m];j++){
 const [tag,id,candidates,steps,cut,solutions]=lines[cursor++].split(' ');
 if(tag!=='result'||Number(id)!==m*10000+j||cut!=='0'||solutions!=='0'||!(Number(steps)>0))throw Error('incomplete search at '+id);
 orbits+=Number(candidates);visits+=Number(steps);largest=Math.max(largest,Number(steps));
}
const sha256=crypto.createHash('sha256').update(raw).digest('hex');
if(lines.length!==cursor||orbits!==5542946||visits!==120107175||largest!==116154||sha256!=='c28d1120b4ccee3d74e7d66e4b1d2965c2e44980fd65d3f265398f484b925386')throw Error('unexpected enumeration totals');
console.log(JSON.stringify({markings:cursor,candidates:orbits,visits,max_visits:largest,cutoffs:0,solutions:0,sha256}));
