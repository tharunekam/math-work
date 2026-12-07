import {readFileSync} from 'node:fs';
import phys from './physical-signed-moment-bfs.cjs';
import {weightedSignedLayers} from './signed-layer-moment-corrections.mjs';
const read=name=>JSON.parse(readFileSync(new URL('./'+name,import.meta.url),'utf8')),equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function compareStatistics(levels,baseline){
 const rows=[];
 for(let r=25;r<=28;r++){const [,bp,bf,bs]=baseline[r],P=BigInt(bp),F=BigInt(bf),S=BigInt(bs);
  let affected=0,firstDeclines=0,meanIncreases=0,squareMeanIncreases=0,varianceIncreases=0,scaledVarianceIncreases=0,scaledVarianceDeclines=0;const secondDeclines=[];
  for(const {n,delta}of levels){const z=delta.find(x=>x[0]===r);if(!z)continue;
   const h=P+BigInt(z[1]),f=F+BigInt(z[2]),s=S+BigInt(z[3]);affected++;if(f<F)firstDeclines++;if(s<S)secondDeclines.push(n);
   if(f*P>F*h)meanIncreases++;if(s*P>S*h)squareMeanIncreases++;
   if((s*h-f*f)*P*P>(S*P-F*F)*h*h)varianceIncreases++;
   if(s*h*F*F>S*P*f*f)scaledVarianceIncreases++;if(s*h*F*F<S*P*f*f)scaledVarianceDeclines++;
  }
  if(meanIncreases!==affected||squareMeanIncreases!==affected||varianceIncreases!==affected)throw Error('per-endpoint comparison');
  rows.push({r,affected,firstDeclines,secondDeclines,meanIncreases,squareMeanIncreases,varianceIncreases,scaledVarianceIncreases,scaledVarianceDeclines});
 }return rows;
}

const index=read('signed-moments-through-28-index.json'),levels=index.shards.flatMap(read),physical=read('physical-signed-moment-ranks-through-28.json');
const baseline=physical.find(x=>x.n===4300).rows;
if(levels.length!==1756||levels.at(-1).n!==4287)throw Error('level cutoff');
if(process.argv.includes('--replay')){
 const q=weightedSignedLayers(28);
 if(!equal(q.stats,index.stats)||q.distinctIntegralEndpoints!==index.distinctIntegralEndpoints||!equal(q.levels,levels))throw Error('full census replay');
}
for(const p of physical){
 if(process.argv.includes('--physical')&&!equal(phys.physicalSignedMoments(p.n,28,8713220),p))throw Error('finite matrix replay');
 if(p.rows.length!==29)throw Error('radius coverage');
 const x=levels.find(x=>x.n===p.n);
 for(const [r,g,f,m] of p.rows){const a=x?.delta.find(z=>z[0]===r)??[r,0,'0','0'],b=baseline[r];
  if(g!==b[1]+a[1]||BigInt(f)!==BigInt(b[2])+BigInt(a[2])||BigInt(m)!==BigInt(b[3])+BigInt(a[3]))throw Error('original signed count disagreement');}
}
const result=compareStatistics(levels,baseline);
if(!equal(result,read('signed-layer-statistics-through-28.json')))throw Error('summary');console.log(JSON.stringify(result));
