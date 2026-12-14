function envelope(rows){
 const N=(a,b)=>{let x=a[1]-b[1],y=a[2]-b[2];return x*x-x*y+y*y};
 const results=[];let checks=0;
 for(const r of rows)for(const phase of ["init","final"]){
  let o=r[phase],ps=r.ps,P=Array.from({length:32},(_,m)=>ps.reduce((z,p,i)=>m>>i&1?z*p:z,1)),A=o.A,B=o.B,CA={},CB={};
  for(const a of A)(CA[a[0]]??=[]).push(a);for(const b of B)(CB[b[0]]??=[]).push(b);
  const dia=X=>Math.max(...X.flatMap(a=>X.map(b=>N(a,b))));
  const cap=(X,Y)=>{let d=dia(X),step=P[X[0][0]]*P[X[0][0]&~Y[0][0]];if(d<step)return 1;let c=1;while(c<X.length&&(c+1)**2*step<=16*d)c++;return c};
  let C=[];for(const [t,X] of Object.entries(CA))for(const [s,Y] of Object.entries(CB)){
   let L=X.flatMap(a=>Y.map(b=>N(a,b))),lb=Math.max(Math.ceil(X.length/cap(X,Y)),Math.ceil(Y.length/cap(Y,X)));
   C.push({t:+t,s:+s,d:t&s,lo:Math.min(...L),hi:Math.max(...L),lb})
  }
  const labels=[...new Set(A.flatMap(a=>B.map(b=>N(a,b))))];
  // Exact count of integer labels per membership weight, not actual distances.
  function hist(Q){
   let endpoints=[...new Set(Q.flatMap(c=>[c.lo,c.hi+1]))].sort((a,b)=>a-b),H=Array(Q.length+1).fill(0);
   for(let k=0;k+1<endpoints.length;k++){let lo=endpoints[k],hi=endpoints[k+1]-1,active=Q.filter(c=>c.lo<=lo&&c.hi>=hi);if(!active.length)continue;
    let exact=P.map(p=>Math.floor(hi/p)-Math.floor((lo-1)/p));
    for(let i=0;i<5;i++)for(let j=0;j<32;j++)if(!(j>>i&1))exact[j]-=exact[j|1<<i];
    if(exact.some(x=>x<0)||exact.reduce((a,b)=>a+b,0)!==hi-lo+1)throw "mobius";
    for(let j=0;j<32;j++)H[active.filter(c=>(c.d&j)===c.d).length]+=exact[j];
   }
   return H;
  }
  function calc(Q){
   if(!Q.length)return 0;let H=hist(Q),need=Q.reduce((a,c)=>a+c.lb,0),k=0;
   for(let i=H.length-1;i>0&&need>0;i--){let take=Math.min(H[i],Math.ceil(need/i));k+=take;need-=take*i}
   if(need>0||k>labels.length)throw "bad relaxation";checks++;
   return k;
  }
  let selected=o.chosen.map(([t,s])=>C.find(c=>c.t===t&&c.s===s)),bound=calc(selected);
  if(bound<o.arithmeticBound)throw "not dominates";
  let best=bound,greedy=[...selected];
  for(let it=0;it<4;it++){let next=null,bestK=best;for(const c of C){let Q=greedy.includes(c)?greedy.filter(z=>z!==c):[...greedy,c];let k=calc(Q);if(k>bestK){bestK=k;next=Q}}
   if(!next)break;greedy=next;best=bestK;
  }
  // Independent verification of actual membership mass and top envelope capacity.
  let H=hist(greedy),actualHist=Array(H.length).fill(0);
  for(const l of labels){let w=greedy.filter(c=>c.lo<=l&&l<=c.hi&&l%P[c.d]===0).length;actualHist[w]++}
  if(actualHist.slice(1).some((v,i)=>v>H[i+1]))throw "actual support histogram";
  let M=greedy.reduce((a,c)=>a+c.lb,0);if(actualHist.reduce((a,v,i)=>a+v*i,0)<M)throw "coverage mass";
  results.push({ps,n:r.n,phase,pairwise:o.arithmeticBound,exactEnvelope:bound,optimizedEnvelope:best,bestPin:o.bestPin,K:o.K,chosen:greedy.map(c=>[c.t,c.s]),need:M,positiveWeightHistogram:H.slice(1)});
 }
 return {checks,configurations:results.length,strictExact:results.filter(r=>r.exactEnvelope>r.pairwise).length,strictOptimized:results.filter(r=>r.optimizedEnvelope>r.pairwise).length,beatsPin:results.filter(r=>r.optimizedEnvelope>r.bestPin).length,results};
}
console.log(JSON.stringify(envelope(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
