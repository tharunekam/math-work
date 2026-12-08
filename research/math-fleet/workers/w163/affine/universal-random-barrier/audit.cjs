function audit(){
 let seed=0x5d6a9c31;function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
 function ok(b,msg){if(!b)throw Error(msg)}
 function C(n,k){let v=1;for(let i=1;i<=k;i++)v=v*(n-i+1)/i;return Math.round(v)}
 function directions(X){let d=new Map;for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){let x=X[i]^X[j];if(!d.has(x))d.set(x,[]);d.get(x).push([i,j])}return d}
 function sample(A,n){let a=A.slice();for(let i=0;i<n;i++){let j=i+rand()%(a.length-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,n)}
 let result={smallSets:0,matchingChecks:0,distributionChecks:0,selectedDirectionOccurrences:0,vertexMasks:0,largeSets:0,samples:0,maxSampleMultiplicity:0,maxMeanRatio:0,maxDirectionalMean:0,thresholdViolations:0};
 for(let q=0;q<100;q++){
  let n=4+rand()%9,D=3+rand()%5;if(n>(1<<D))n=1<<D;
  let X=sample(Array.from({length:1<<D},(_,i)=>i),n),d=directions(X),entries=[...d.values()];
  let ds=entries.map(e=>{let seen=new Set;for(let [a,b] of e){ok(!seen.has(a)&&!seen.has(b),"not matching");seen.add(a);seen.add(b)}result.matchingChecks++;return Array(e.length+1).fill(0)});
  for(let z=0;z<(1<<n);z++){result.vertexMasks++;for(let i=0;i<entries.length;i++){let m=0;for(let [a,b] of entries[i])if((z>>a&1)&&(z>>b&1))m++;ds[i][m]++;result.selectedDirectionOccurrences++}}
  for(let i=0;i<entries.length;i++){let m=entries[i].length;for(let j=0;j<=m;j++){ok(ds[i][j]===C(m,j)*3**(m-j)*2**(n-2*m),"binomial distribution");result.distributionChecks++}}
  result.smallSets++;
 }
 for(let q=0;q<36;q++){
  let D=6+rand()%5,N=1<<D;let n=q%3===0?N:Math.min(N,32+rand()%Math.min(N-31,512));
  let X=sample(Array.from({length:N},(_,i)=>i),n),d=directions(X),m=Math.max(...[...d.values()].map(e=>e.length)),p=1/Math.sqrt(m),s=n*p,t=Math.ceil(4*Math.log2(n));
  result.largeSets++;
  for(let z=0;z<16;z++){
   let Y=X.filter(()=>rand()/4294967296<p),e=directions(Y),M=e.size?Math.max(...[...e.values()].map(x=>x.length)):0;
   result.samples++;result.maxSampleMultiplicity=Math.max(result.maxSampleMultiplicity,M);
   result.maxMeanRatio=Math.max(result.maxMeanRatio,Math.round(1000*Y.length/s)/1000);
   result.maxDirectionalMean=Math.max(result.maxDirectionalMean,Math.round(1e9*m*p*p)/1e9);
   if(M>=t)result.thresholdViolations++;
   for(let [dir,es] of e){ok(es.length<=(d.get(dir)||[]).length,"sample new direction");let seen=new Set;for(let [a,b] of es){ok(!seen.has(a)&&!seen.has(b),"sample not matching");seen.add(a);seen.add(b)}}
  }
 }
 return result;
}
console.log(JSON.stringify(audit()));
