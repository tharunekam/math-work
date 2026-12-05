const row=[0,6,14,23,47,68,120,252,324,540,725,1513,1930,2779,3532,4370,5284,6097,7145,8294,9358];
const triples=new Set(), maxima=[];
let best=0n,den=1n,placements=0;
for(let i=0;i<row.length;i++){
  if(!Number.isSafeInteger(row[i])||row[i]<0||(i&&row[i]<=row[i-1]))throw Error("row order");
  for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const sum=row[i]+row[j]+row[k];
    if(triples.has(sum)) throw Error("triple collision: "+[i,j,k]);
    triples.add(sum);
    placements++;
  }
  const a=BigInt(row[i]),d=BigInt(i+1)**3n;
  if(a*den>best*d){best=a;den=d;maxima.length=0;maxima.push(i+1);}
  else if(a*den===best*d){maxima.push(i+1);}
}
function gcd(a,b){return b?gcd(b,a%b):a;}
const g=gcd(best,den);
if(best/g!==5284n||den/g!==4913n||maxima.join(",")!=="17"||triples.size!==1771)throw Error("unexpected result");
console.log(JSON.stringify({row,ranks:row.length,sorted_triples:placements,distinct_sums:triples.size,maximum:[Number(best/g),Number(den/g)],attaining_ranks:maxima},null,2));
