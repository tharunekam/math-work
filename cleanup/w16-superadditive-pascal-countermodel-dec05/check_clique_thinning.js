// Exact integer combinatorics and separately labeled numerical diagnostic.
function replay(){
 const out={graphs:0,inducedSubsets:0,weightedSamples:0,integerAssertions:0,numericAssertions:0,failures:0};
 const ck=(x)=>{out.integerAssertions++;if(!x){out.failures++;throw Error("integer check");}};
 const nc=(x)=>{out.numericAssertions++;if(!x){out.failures++;throw Error("numeric check");}};
 const f=x=>x===0?1:Math.abs(x-1)<1e-7?0.5:(x*Math.log(x)-x+1)/((x-1)**2);
 for(let n=1;n<=6;n++){
  const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
  const pc=Array.from({length:1<<n},(_,x)=>x.toString(2).replace(/0/g,"").length);
  for(let g=0;g<2**pairs.length;g++){
   out.graphs++;let adj=Array(n).fill(0);for(let z=0;z<pairs.length;z++)if((g>>z)&1){let [i,j]=pairs[z];adj[i]|=1<<j;adj[j]|=1<<i;}
   let E=[],T=[],C=[],alpha=0;
   for(let u=0;u<1<<n;u++){
    let h=pc[u],ds=0,wedges=0,tri3=0,c=0;
    for(let i=0;i<n;i++)if(u>>i&1){
      let d=pc[adj[i]&u];ds+=d;wedges+=d*(d-1);
      for(let j=i+1;j<n;j++)if(u>>j&1){let a=pc[adj[i]&adj[j]&u];c=Math.max(c,a);if(adj[i]>>j&1)tri3+=a;}
    }
    ck(ds%2===0&&tri3%3===0);E[u]=ds/2;T[u]=tri3/3;C[u]=c;
    ck(wedges<=c*h*(h-1));ck(ds*ds<=h*(ds+c*h*(h-1)));ck(tri3<=c*E[u]);out.inducedSubsets++;
    if(ds===0)alpha=Math.max(alpha,h);
   }
   const full=(1<<n)-1;
   for(let den of (n<=5?[2,3]:[2])){
    let weightSum=0,vertices=0,edges=0,triangles=0,retained=0,remainingEdges=0;
    for(let u=0;u<=full;u++){
      let w=(den-1)**(n-pc[u]);weightSum+=w;vertices+=w*pc[u];edges+=w*E[u];triangles+=w*T[u];
      let v=u;
      while(T[v]>0){
       let i0=-1;
       for(let i=0;i<n&&i0<0;i++)if(v>>i&1)for(let j=i+1;j<n&&i0<0;j++)if((v>>j&1)&&(adj[i]>>j&1)&&(adj[i]&adj[j]&v))i0=i;
       if(i0<0)throw Error("triangle witness");v^=1<<i0;
      }
      ck(T[v]===0&&pc[v]>=pc[u]-T[u]&&E[v]<=E[u]);retained+=w*pc[v];remainingEdges+=w*E[v];out.weightedSamples++;
    }
    ck(weightSum===den**n);ck(vertices*den===n*weightSum);ck(edges*den**2===E[full]*weightSum);ck(triangles*den**3===T[full]*weightSum);
    ck(retained>=vertices-triangles&&remainingEdges<=edges);
    const x=(vertices-triangles)/weightSum;
    if(x>0)nc(alpha+1e-9>=x*f(2*edges/weightSum/x));
   }
  }
 }
 return out;
}
console.log(JSON.stringify(replay(),null,2));
