const fs=require('node:fs'),path=require('node:path');
const file=process.argv[2]||path.join(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv');
const rows=fs.readFileSync(file,'utf8').trim().split(/\r?\n/).slice(1).map(l=>l.split(',').map(BigInt));
const F=[0n,1n];
while(F.length<Math.max(...rows.map(x=>x.length))+4)F.push(F.at(-1)+F.at(-2));
const counts={above:0,below:0,loss:0,small_base:0};
for(const [n,...g] of rows)for(let d=4;d<=g.length;d++){
 const a=g[d-1],b=g[d]||0n,u=4n*F[d+1],v=4n*F[d+2],e=u-a,f=v-b;
 const above=b*b>a*b+a*a;
 if(b*b===a*b+a*a || above!==(d%2===1 && e===0n && f===0n))throw Error('growth at '+n+','+d);
 if(above)counts.above++;else counts.below++;
 if(e||f){counts.loss++;if(f*f<=e*f+e*e)throw Error('deficit at '+n+','+d);}
 if(n<=34n&&d<=9)counts.small_base++;
}
if(counts.small_base!==186||counts.above!==8705||counts.loss!==23839)throw Error('input mismatch');
console.log(counts);
