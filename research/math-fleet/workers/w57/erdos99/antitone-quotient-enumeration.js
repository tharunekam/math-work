function enumerate(n){
 let total=0, strong=0, trees=0;
 const adj=Array(n).fill(0);
 function run(i,limit){
  if(i===n){
   total++;
   let reached=1, old=0;
   while(old!==reached){old=reached;for(let j=0;j<n;j++)if(reached&(1<<j))reached|=adj[j]}
   if(reached!==((1<<n)-1))return;
   reached=1;old=0;
   while(old!==reached){old=reached;for(let j=0;j<n;j++)if(adj[j]&reached)reached|=1<<j}
   if(reached!==((1<<n)-1))return;
   strong++;
   let edges=[];
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
     let x=!!(adj[a]&(1<<b)),y=!!(adj[b]&(1<<a));
     if(x!==y)throw Error("nonreciprocal strong graph");
     if(x)edges.push([a,b]);
   }
   edges.sort((a,b)=>a[0]-b[0]||b[1]-a[1]);
   if(edges.length!==n-1)throw Error("not tree");
   if(edges[0][0]!==0||edges[0][1]!==n-1)throw Error("outer edge absent");
   for(let k=1;k<edges.length;k++){
    let [a,b]=edges[k-1], [c,d]=edges[k];
    if(!((c===a+1&&d===b)||(c===a&&d===b-1)))throw Error("not nested unit step");
   }
   let [lo,hi]=edges[edges.length-1];
   let loops=0;for(let j=0;j<n;j++)if(adj[j]&(1<<j)){if(j!==lo&&j!==hi)throw Error("wrong loop");loops++}
   if(loops>1)throw Error("two loops");
   trees++;return;
  }
  for(let mask=0;mask<(1<<(limit+1));mask++){
   adj[i]=mask;let m=limit;if(mask){m=0;while(!(mask&(1<<m)))m++}
   run(i+1,m);
  }
 }
 run(0,n-1);if(strong!==3*2**(n-2))throw Error("count mismatch");return {n,total,strong,trees}
}
console.log(JSON.stringify([2,3,4,5,6,7].map(enumerate),null,2));
