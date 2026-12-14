function massReplay(input,frontier){
 const N=([x,y],[u,v])=>((2*(x-u)-(y-v))**2+3*(y-v)**2)/4;
 function splitPart(L){let B=1,a=L;for(let p=2;p*p<=a;p++)while(a%p===0){a/=p;if(p%3===1)B*=p}if(a>1&&a%3===1)B*=a;return B}
 let rows=[],stats={edges:0,labels:0,thresholdScopes:0,exactLabelMassTests:0};
 for(let row of input.rows){
  let fr=frontier.rows.find(r=>r.si===row.si&&r.n===row.n),hist=new Map;for(let b of row.B)for(let a of row.A){let L=N(a,b);hist.set(L,(hist.get(L)||0)+1)}
  if(hist.size!==row.K)throw Error("palette");
  let supportHist={},maxSupport=0,allMass=fr.fits.reduce((s,x)=>s+Math.log(x.p),0),maxWeight=0,coveredLabels=0,coveredEdges=0;
  for(let [L,e] of hist){let support=fr.fits.filter(x=>L%x.p===0),w=support.reduce((s,x)=>s+Math.log(x.p),0),k=support.length;maxSupport=Math.max(maxSupport,k);maxWeight=Math.max(maxWeight,w);if(!supportHist[k])supportHist[k]={labels:0,edges:0};supportHist[k].labels++;supportHist[k].edges+=e;if(k){coveredLabels++;coveredEdges+=e}}
  let scopes=[];
  for(let threshold of [4,8,16,24,32,48,64,96,128,192,216]){
   let pool=fr.fits.filter(x=>x.q<=threshold);if(!pool.length)continue;let q=Math.max(...pool.map(x=>x.q)),P=pool.reduce((a,x)=>a*BigInt(x.p),1n),goodLabels=0,goodEdges=0;
   for(let [L,e] of hist){let B=splitPart(L),Sprod=pool.filter(x=>L%x.p!==0).reduce((a,x)=>a*BigInt(x.p),1n);if(Sprod>=BigInt(B)**BigInt(q)&&Sprod>=BigInt(row.n)){goodLabels++;goodEdges+=e}stats.exactLabelMassTests++}
   stats.thresholdScopes++;scopes.push({threshold,q,primes:pool.length,productDigits:P.toString().length,goodLabels,goodEdges,totalEdges:row.n**2,goodFraction:goodEdges/row.n**2})
  }
  stats.edges+=row.n**2;stats.labels+=row.K;rows.push({si:row.si,n:row.n,K:row.K,feasiblePrimes:fr.fits.length,allLogMass:allMass,maxSupport,maxWeight,coveredLabels,coveredEdges,supportHist,scopes})
 }
 return {classification:"RESEARCH_ONLY",stats,rows}
}
const fs=require('fs');console.log(JSON.stringify(massReplay(JSON.parse(fs.readFileSync(process.argv[2],'utf8')),JSON.parse(fs.readFileSync(process.argv[3],'utf8'))),null,2));
