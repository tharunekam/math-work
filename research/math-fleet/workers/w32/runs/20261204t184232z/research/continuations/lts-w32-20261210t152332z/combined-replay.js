function checkCombined(data){
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],N=([x,y])=>x*x+y*y,conj=([x,y])=>[x,-y],pow=(a,n)=>{let z=[1n,0n];for(let k=0;k<n;k++)z=mul(z,a);return z},diff=([x,y],[u,v])=>[x-u,y-v],assert=(b,m)=>{if(!b)throw Error(m)};
 let injectiveRows=0,checkedCollisionDifferences=0,witness=null,checkedPairs=0,eligibleRows=0;
 for(const c of data){
 const A=c.base.map(z=>z.map(BigInt)),ds=c.deltas.map(z=>z.map(BigInt)),ps=ds.map(N),X=A.map(N).reduce((a,b)=>a>b?a:b),words=[];
 function rec(v){if(v.length===c.levels.length){words.push(v);return}for(let j=0;j<=c.levels[v.length];j++)rec(v.concat(j))}rec([]);
 const factors=words.map(w=>w.reduce((z,j,i)=>mul(z,mul(pow(ds[i],j),pow(conj(ds[i]),c.levels[i]-j))),[1n,0n])),C=factors.map(g=>A.map(a=>mul(g,a)));
 for(let i=0;i<c.m;i++)for(let j=0;j<c.m;j++)if(i!==j){
  const gap=words[i].map((x,k)=>x-words[j][k]),D=gap.reduce((z,d,k)=>mul(z,pow(d>0?ds[k]:conj(ds[k]),Math.abs(d))),[1n,0n]),q=N(D);
  for(let a=0;a<A.length;a++){
   const row=new Map();for(let b=0;b<A.length;b++){const [x,y]=C[i][a],[u,v]=C[j][b],L=(x+u)**2n+(y+v)**2n;checkedPairs++;
    if(row.has(L)){const b0=row.get(L),w=mul(diff(A[b],A[b0]),conj(D));assert(w.every(x=>x%q===0n),"combined ideal congruence");checkedCollisionDifferences++;if(!witness)witness={deltas:c.deltas,levels:c.levels,gap,words:[words[i],words[j]],basePin:A[a].map(String),opposite:[A[b0].map(String),A[b].map(String)],label:String(L),combinedNorm:String(q)}}else row.set(L,b);
   }
   if(q>4n*X){eligibleRows++;assert(row.size===A.length,"combined large-gap injectivity");injectiveRows++}
  }
 }
 const r=c.levels.length,lower=c.K0+(c.m-1-r)*c.n0+r*Math.ceil(c.n0/2);assert(c.K>=lower,"improved full bound");
 }
 return {injectiveRows,eligibleRows,checkedCollisionDifferences,checkedPairs,witness};
}
console.log(JSON.stringify(checkCombined(JSON.parse(require('node:fs').readFileSync('multilevel.json','utf8'))),null,2));
