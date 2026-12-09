'use strict';
const fs=require('node:fs'),vm=require('node:vm');
const read=name=>JSON.parse(fs.readFileSync(name,'utf8'));
const base=__dirname+'/';
const decode=vm.runInNewContext(fs.readFileSync(base+'check-period-map-r41.js','utf8')+'\n;checkFullShards');
const full=decode([read(process.argv[2]),read(process.argv[3])],read(process.argv[4]));
const witness=read(process.argv[4]).samples.find(s=>s.time===137438953476);
let row=BigInt('0x'+witness.state),j=0;
for(;j<80;j++){if((row>>BigInt(2*j+1))&1n)break;row^=(row<<1n)|(row<<2n);}
if(j!==48||!full.results[1].residues.includes(witness.time))throw Error('physical witness');
const remaining=full.results[1].residues.filter(x=>x!==witness.time),n=remaining.length,P=2**41;
const spans=[];
for(let k=2;k<=n+1;k++) spans.push({points:k,min_span:2*Math.min(...remaining.map((x,i)=>remaining[(i+k-1)%n]+Math.floor((i+k-1)/n)*P-x))});
const progression_differences=[],set=new Set(remaining);
for(let k=3;k<=8;k++){
  const gaps=new Set();
  for(const a of remaining)for(const b of remaining){const d=(b-a+P)%P;if(d&&Array.from({length:k},(_,j)=>(a+j*d)%P).every(x=>set.has(x)))gaps.add(d);}
  progression_differences.push([k,[...gaps].sort((a,b)=>a-b)]);
}
console.log(JSON.stringify({...full,excluded_at_bit_97:witness,remaining,spans,progression_differences},null,2));
