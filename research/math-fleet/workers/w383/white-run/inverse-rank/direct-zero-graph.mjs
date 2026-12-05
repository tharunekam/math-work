function directZeroGraph(t){
 if(t<1||t>12)throw Error('depth must be between 1 and 12');
 const N=2**(2*t),mask=N-1,dist=new Int32Array(N);dist.fill(-1);
 function next(s){let x=s<<1;for(let j=0;j<t;j++)x=x^((x>>>1)|(x>>>2));return ((s<<1)&mask)|(x&1)}
 let largest=0,maxState=0,cycleSites=0,cycleCount=0;const periods=new Map(),path=[];
 for(let s=0;s<N;s++){
   if(dist[s]>=0)continue;path.length=0;let q=s;
   while(dist[q]===-1){dist[q]=-2;path.push(q);q=next(q)}
   if(dist[q]===-2){const j=path.indexOf(q);const m=path.length-j;cycleSites+=m;cycleCount++;periods.set(m,1+(periods.get(m)||0));for(let i=j;i<path.length;i++)dist[path[i]]=0;}
   let k=dist[q];while(path.length){const z=path.pop();if(dist[z]<0)dist[z]=++k;else k=dist[z];if(k>largest){largest=k;maxState=z;}}
 }
 return {depth:t,states:N,transient:largest,witnessState:maxState,periodicStates:cycleSites,cycles:cycleCount,periods:[...periods].sort((a,b)=>a[0]-b[0])};
}
console.log(JSON.stringify(Array.from({length:12},(_,i)=>directZeroGraph(i+1)),null,2));
