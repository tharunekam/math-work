'use strict';

// An assignment dual at the end of a radial interval works throughout it
// by concavity of the weighted sum of logarithms.
function lowerCosts(record, numerator, denominator, logBounds) {
  const m=record.n-1, n=BigInt(record.n), P=BigInt(record.naturalPermanent);
  const scale=1n<<70n, floor=(a,b)=>a/b-(a%b<0n?1n:0n);
  return Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>{
    const d=BigInt(i+1),e=BigInt(j+1),b=BigInt(numerator),a=BigInt(denominator);
    const low=logBounds(a*d+b*(e-d),a*d)[0];
    const weight=BigInt(record.occupancyNumerators[i]);
    const common=4n*P*a*n*n;
    return floor(4n*a*n*n*weight*low-P*b*(e-d)**2n*scale,common);
  }));
}

function dual(matrix) {
  const m=matrix.length,d=Array(m).fill(0n);
  for(let step=0;step<m;step++){
    let changed=false;
    for(let i=0;i<m;i++)for(let j=0;j<m;j++){
      const upper=d[i]+matrix[i][j];
      if(d[j]>upper){d[j]=upper;changed=true;}
    }
    if(!changed) {
      for(let i=0;i<m;i++)for(let j=0;j<m;j++)
        if(matrix[i][j]<d[j]-d[i])throw Error('assignment dual');
      return d.map(String);
    }
  }
  return null;
}

function run(records,logBounds) {
  const hundredthsOfPercent={30:136,31:131,32:126,33:122,34:117,35:113,36:110,37:106,38:103,39:100,40:97,41:94,42:92,43:89,44:87,45:85};
  return records.filter(z=>Object.hasOwn(hundredthsOfPercent,z.n)).map(z=>{
    const numerator=hundredthsOfPercent[z.n],denominator=10000;
    const graph=lowerCosts(z,numerator,denominator,logBounds),p=dual(graph);
    if(!p)throw Error('no certificate for '+z.n);
    const upperGraph=lowerCosts(z,numerator+1,denominator,logBounds);
    // The next rounded lower-bound assignment test is separately reported.
    // Its failure is not a mathematical upper bound for the true permanent.
    const nextLowerTestHasPotential=!!dual(upperGraph);
    return {n:z.n,numerator,denominator,edges:graph.length**2,potential:p,nextLowerTestHasPotential};
  });
}
module.exports={lowerCosts,dual,run};
if(require.main===module){
  const path=require('node:path'),fs=require('node:fs');
  const root=path.resolve(__dirname,'../../../arithmetic');
  const records=['natural-occupancy-21-36.json','natural-occupancy-37-54.json'].flatMap(s=>JSON.parse(fs.readFileSync(path.join(root,s),'utf8')));
  const {logBounds}=require(path.join(root,'column-block-capacity/tangent.js'));
  console.log(JSON.stringify(run(records,logBounds),null,2));
}
