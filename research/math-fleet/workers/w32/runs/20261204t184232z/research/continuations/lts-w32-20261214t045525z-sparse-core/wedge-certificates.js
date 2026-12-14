// node wedge-certificates.js annular-results.json
const fs=require('fs');
function certificates(old){
 const row=old[0], W=row.coordinates,N=W.length;
 const dist=(a,b)=>{let x=a[0]-b[0],y=a[1]-b[1];return x*x-x*y+y*y};
 const M=W.map(a=>W.map(b=>dist(a,b)));
 const L=[...new Set(M.flat())].filter(x=>x>0).sort((a,b)=>a-b);
 let seed=1730291;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296};
 let cases=[],strict=[],stronger=[], totals={trials:0,nonedge:0,degree:0,wedge:0,wedgeOnly:0,sortedOnly:0};
 for(let trial=0;trial<240;trial++){
   const threshold=0.15+0.5*(trial%12)/11;
   const T=L.filter(l=>rand()<threshold),S=new Set(T);
   const G=M.map(r=>Uint8Array.from(r,l=>S.has(l)?1:0));
   const deg=G.map(r=>r.reduce((a,b)=>a+b,0));
   const weights=[];
   for(let i=0;i<N;i++)for(let j=0;j<i;j++)if(!G[i][j]){
      let q=0;for(let k=0;k<N;k++)q+=G[i][k]*G[j][k];weights.push(q)
   }
   weights.sort((a,b)=>a-b);const cap=deg.map(x=>Math.floor(x*x/4)).sort((a,b)=>b-a);
   for(let n of [36,39,42,44]){
     const h=N-2*n, count=n*n, nonedge=weights.length<count,degree=deg.filter(x=>x>n+h-1).length>h;
     let upper=cap.slice(0,h).reduce((a,b)=>a+b,0),lower=weights.slice(0,count).reduce((a,b)=>a+b,0),uniformLower=(weights[0]??0)*count;
     let wedge=!nonedge&&lower>upper,uniform=!nonedge&&uniformLower>upper;
     totals.trials++;totals.nonedge+=Number(nonedge);totals.degree+=Number(degree);totals.wedge+=Number(wedge);totals.wedgeOnly+=Number(wedge&&!nonedge&&!degree);totals.sortedOnly+=Number(wedge&&!uniform&&!nonedge&&!degree);
     let r={trial,n,h,T,nonedge_count:weights.length,high_degree:deg.filter(x=>x>n+h-1).length,min_common:weights[0]??null,lower,upper,uniformLower,nonedge,degree,wedge,uniform};
     if(wedge&&!nonedge&&!degree)strict.push(r);
     if(wedge&&!uniform&&!nonedge&&!degree)stronger.push(r);
     cases.push(r)
   }
 }
 return {ambient:N,source_index:0,totals,cases,strict_examples:strict.slice(0,4),sorted_only_examples:stronger.slice(0,4)}
}
console.log(JSON.stringify(certificates(JSON.parse(fs.readFileSync(process.argv[2]))),null,2));
