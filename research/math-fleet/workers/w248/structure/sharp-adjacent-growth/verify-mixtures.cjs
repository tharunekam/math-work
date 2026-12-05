const fs=require('node:fs'),path=require('node:path');
const infile=process.argv[2]||path.join(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv');
const rows=fs.readFileSync(infile,'utf8').trim().split(/\r?\n/).slice(1).map(s=>s.split(',').map(BigInt));
let s=[1n,4n,11n,20n,32n];
while(s.length<Math.max(...rows.map(r=>r.length))+1)s.push(s.at(-1)+s.at(-2));
let levels=0,full=0,strict=0,anomalies=0;const histogram={};
for(const [n,...g] of rows){
  let first=g.findIndex((v,i)=>v<s[i]);
  if(first<0)first=g.length;
  let previous=null,decreasing=false,valley=false;
  for(let j=0;j<g.length;j++){
    const a=g[j]*s[j+1]-(g[j+1]||0n)*s[j],b=s[j]*s[j+1];
    if(a<0n)throw Error('negative mixture coefficient '+n+','+j);
    if(j>=3 && j>=first && a===0n)throw Error('unexpected normalized plateau');
    if(a===0n)full++;else strict++;
    if(j>=3){if(previous){const cmp=a*previous[1]-previous[0]*b;if(cmp<0n)decreasing=true;if(cmp>0n&&decreasing)valley=true;}previous=[a,b];}
  }
  if(valley)anomalies++;
  histogram[first]=(histogram[first]||0)+1;levels++;
}
console.log(JSON.stringify({levels,full,strict,cutoff_mass_not_unimodal_from_three:anomalies,first_loss:histogram}));
