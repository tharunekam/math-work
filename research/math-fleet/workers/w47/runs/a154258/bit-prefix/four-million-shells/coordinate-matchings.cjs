function exactMatchingPrefix(B){
 const comp=new Uint8Array(B+1);comp[0]=comp[1]=comp[2]=1;for(let k=4;k<=B;k+=2)comp[k]=1;for(let p=3;p*p<=B;p+=2)if(!comp[p])for(let k=p*p;k<=B;k+=2*p)comp[k]=1;
 const f=[0,1];while(f.at(-1)<B)f.push(f.at(-1)+f.at(-2));let lists=[[],[]];for(let i=2;i<f.length;i++)for(let j=2;f[j]**2+f[i]<=B;j++){if(!((f[i]%2)||(f[j]%2)))continue;let v=f[i]+f[j]**2;lists[(1+v)%2].push([v,i,j])}
 let state=64614031;for(let edges of lists){for(let i=edges.length-1;i>0;i--){state=(Math.imul(state,1664525)+1013904223)>>>0;const z=state%(i+1);[edges[i],edges[z]]=[edges[z],edges[i]]}}
 function compatible(a,b){return a[0]!==b[0]&&a[1]!==b[1]&&a[2]!==b[2]}
 const bad=[[],[],[]],lastWitness=[[],[],[]];let fallback=0,exactVisits=0;
 for(let n=0;n<=B;n++){
  const possible=[],match=[];for(const w of lists[n%2]){const p=n-w[0];if(p<3||comp[p])continue;possible.push(w);if(match.every(e=>compatible(w,e))){match.push(w);if(match.length===3)break}}
  if(match.length===3)continue;fallback++;let best=match.slice();outer:for(let i=0;i<possible.length;i++){if(!best.length)best=[possible[i]];for(let j=i+1;j<possible.length;j++){if(!compatible(possible[i],possible[j]))continue;if(best.length<2)best=[possible[i],possible[j]];for(let k=j+1;k<possible.length;k++){exactVisits++;if(compatible(possible[i],possible[k])&&compatible(possible[j],possible[k])){best=[possible[i],possible[j],possible[k]];break outer}}}}
  if(best.length===3)continue;for(let t=best.length;t<3;t++){bad[t].push(n);lastWitness[t]=possible.map(([v,i,j])=>[n-v,i,j])}}
 return {B,labels:lists.map(x=>x.length),greedy_fallbacks:fallback,exhaustive_third_edge_visits:exactVisits,sharp_thresholds:bad.map((a,i)=>({required:i+1,failures:a.length,last:a.at(-1),complete_last_fiber:lastWitness[i],last_failures:a.slice(-100)}))}}
console.log(JSON.stringify(exactMatchingPrefix(4004000)));
