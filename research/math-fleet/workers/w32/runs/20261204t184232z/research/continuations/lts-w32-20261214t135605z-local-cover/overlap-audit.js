function audit(data){
 const sq=(a,b)=>{let x=a[0]-b[0],y=a[1]-b[1];return ((2*x-y)**2+3*y*y)/4},ceil=(x,y)=>Math.floor((x+y-1)/y);
 let rows=[],fibers=0,strictFiber=0,incidences=0,edges=0;
 for(let row of data.rows)for(let variant of ["control","allowed","core"]){
  let x=row[variant],n=row.n,ps=row.ps,P=ps.reduce((a,b)=>a*b,1),R2=x.R2,k=ps.length;
  let M=Math.floor((1+2*Math.sqrt(R2/P))**2);let test=j=>{let t=BigInt((j-1)*P-4*R2);return t<=0n||t*t<=16n*BigInt(R2)*BigInt(P)};if(!test(M)||test(M+1))throw Error("packing");
  const words=t=>{let out=[];for(let w=0;w<2**k;w++)if(t.every((u,i)=>u===3||u===1+(w>>i&1)))out.push(w);return out};
  let all=x.A_tags.concat(x.B_tags),oc=Array(2**k).fill(0);for(let t of all)for(let w of words(t)){oc[w]++;incidences++}if(oc.some(c=>c>M)||oc.reduce((a,b)=>a+b,0)>M*2**k)throw Error("weighted occupancy");
  let bestPlain=0,bestWeighted=0,ownFibers=0;
  for(let [A,B,TA,TB] of [[x.A,x.B,x.A_tags,x.B_tags],[x.B,x.A,x.B_tags,x.A_tags]]){
   for(let i=0;i<n;i++){
    let a=A[i],t=TA[i],ca=t.filter(v=>v===3).length,den=2**ca*M,F=new Map(),sum=0;
    for(let j=0;j<n;j++){let u=TB[j],L=sq(a,B[j]),cc=t.filter((v,h)=>v===3&&u[h]===3).length,weight=2**cc;sum+=weight;let f=F.get(L)||{weight:0,count:0,wordCount:new Map()};f.weight+=weight;f.count++;let candidates=words(u).filter(w=>ps.every((p,h)=>t[h]===3|| (1+(w>>h&1))===(L%p===0?t[h]:3-t[h])));if(candidates.length!==weight)throw Error("signature count");for(let w of candidates)f.wordCount.set(w,(f.wordCount.get(w)||0)+1);F.set(L,f);edges++}
    for(let f of F.values()){fibers++;ownFibers++;if(f.weight>den||f.wordCount.size>2**ca||[...f.wordCount.values()].some(v=>v>M))throw Error("fiber bound");if(f.weight>f.count)strictFiber++}
    bestPlain=Math.max(bestPlain,ceil(n,den));bestWeighted=Math.max(bestWeighted,ceil(sum,den));
    if(ceil(sum,den)>F.size||F.size>x.K)throw Error("actual labels")
   }
  }
  rows.push({ps,n,variant,K:x.K,M,weightedOccupancy:oc.reduce((a,b)=>a+b,0),capacity:2**k*M,maxClassOccupancy:Math.max(...oc),fibers:ownFibers,bestPlain,bestWeighted});
 }
 return {classification:"RESEARCH_ONLY",rows,summary:{cases:rows.length,orderedMixedEdges:edges,actualFibers:fibers,weightedFiberStrict:strictFiber,physicalSignatureIncidences:incidences,strictIntegerPaletteCap:rows.filter(x=>x.bestWeighted>x.bestPlain).length,actualExclusions:0}}
}
console.log(JSON.stringify(audit(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
