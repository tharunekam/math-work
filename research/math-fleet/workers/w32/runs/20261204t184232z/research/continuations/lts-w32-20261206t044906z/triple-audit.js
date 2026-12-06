function audit(data){
 const out=[]; const N=([x,y],[u,v])=>{x=BigInt(x);y=BigInt(y);u=BigInt(u);v=BigInt(v);return x*x+y*y+u*u+v*v-2n*(x*u+y*v)};
 const m=(a,p)=>(a%p+p)%p;
 const sqrt=p=>{let s=1;while(m(s*s+1,p))s++;return s};
 for(const d of data){
  let H={};let E=0;const split=(a,b,p)=>{let s=sqrt(p);return m(a[0]+s*a[1]-b[0]-s*b[1],p)===0||m(a[0]-s*a[1]-b[0]+s*b[1],p)===0};
  const covered=(a,b)=>d.blocks.every(bl=>bl.some(p=>split(a,b,p)));
  let S=new Set(d.A.concat(d.B).map(JSON.stringify));if(S.size!==2*d.n)throw Error("overlap");
  for(let a of d.A)for(let b of d.B){let t=N(a,b).toString();H[t]=(H[t]||0)+1;E+=Number(covered(a,b));}
  if(E!==d.edges||JSON.stringify(Object.entries(H).map(([k,v])=>[Number(k),v]).sort((a,b)=>a[0]-b[0]))!==JSON.stringify(d.h))throw Error("palette mismatch");
  let disk=[];for(let x=-d.R;x<=d.R;x++)for(let y=-d.R;y<=d.R;y++)if(x*x+y*y<=d.R*d.R)disk.push([x,y]);
  let P=d.triple.P;
  let c=d.B.filter(b=>P.every(a=>covered(a,b))).length,phys=disk.filter(b=>P.every(a=>covered(a,b))).length;
  if(c!==d.triple.c||phys!==d.physical)throw Error("physical mismatch");
  let local=d.blocks.map((bl,i)=>{
   // Exhaustively enumerate local field points, classified by the subset
   // of pins covered; use independent OR convolution to count full coverage.
   let dp=Array(8).fill(0n);dp[0]=1n;
   for(let p of bl){let v=Array(8).fill(0n);for(let x=0;x<p;x++)for(let y=0;y<p;y++){let mask=0;for(let j=0;j<3;j++)if(N(P[j],[x,y])%BigInt(p)===0n)mask|=1<<j;v[mask]++;}
    let next=Array(8).fill(0n);for(let a=0;a<8;a++)for(let b=0;b<8;b++)next[a|b]+=dp[a]*v[b];dp=next;
   }
   let l=d.local[i],den=BigInt(l.den);if(dp.reduce((a,b)=>a+b,0n)!==den||dp[7]>BigInt(l.dedupWeight))throw Error("union density");
   // Alternative exact weighted assignment count from inclusion over
   // equality classes of selected pins, not via CRT coordinate constraints.
   let count=0,weight=0n;let p0=bl[0],p1=bl[1];
   for(let x=0;x<4;x++)for(let y=0;y<4;y++)for(let z=0;z<4;z++){
    let code=[x,y,z],ok=true,idx=1n;
    for(let k=0;k<4;k++){let J=[0,1,2].filter(j=>code[j]===k);if(!J.length)continue;
     let p=k<2?p0:p1,s=k%2===0?1:-1,t=s*sqrt(p);
     idx*=BigInt(p);
     if(J.some(j=>m(P[j][0]-P[J[0]][0]+t*(P[j][1]-P[J[0]][1]),p)!==0))ok=false;
    }
    if(ok){count++;weight+=den/idx}
   }
   if(count!==l.cnt||String(weight)!==l.weighted)throw Error("assignment mismatch");
   return {primeBlock:bl,exactCRTResidues:String(dp[7]),den:String(den),assignmentCount:count,weightedNumerator:String(weight)};
  });
  // Compute exact maximum common covered neighbors for all triples of A,
  // separately for the actual B and the entire physical disk via bitsets.
  const words=Math.ceil(disk.length/32), bits=d.A.map(a=>{let v=new Uint32Array(words);for(let i=0;i<disk.length;i++)if(covered(a,disk[i]))v[i>>>5]|=1<<(i&31);return v});
  const bbits=new Uint32Array(words);let bset=new Set(d.B.map(JSON.stringify));for(let i=0;i<disk.length;i++)if(bset.has(JSON.stringify(disk[i])))bbits[i>>>5]|=1<<(i&31);
  const pc=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
  let allMax=0,actualMax=0,closeMax=0,closeCount=0,triples=0;
  for(let i=0;i<d.n;i++)for(let j=i+1;j<d.n;j++)for(let k=j+1;k<d.n;k++){
   triples++;let phys=0,act=0;
   for(let w=0;w<words;w++){let q=bits[i][w]&bits[j][w]&bits[k][w];if(q){phys+=pc(q);act+=pc(q&bbits[w]);}}
   allMax=Math.max(allMax,phys);actualMax=Math.max(actualMax,act);
   // H=288 R²/(eta n), evaluated without floating point.
   let dist=Math.max(Number(N(d.A[i],d.A[j])),Number(N(d.A[i],d.A[k])),Number(N(d.A[j],d.A[k])));
   if(dist*d.edges<=288*d.R*d.R*d.n){closeCount++;closeMax=Math.max(closeMax,phys)}
  }
  out.push({blocks:d.blocks,n:d.n,actualEdges:E,histogramEntries:Object.keys(H).length,local,allMax,actualMax,closeMax,closeCount,triples,diskSize:disk.length,fullCoverImpossible:allMax<d.n});
 }
 return out;
}
const fs=require('fs'); console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
