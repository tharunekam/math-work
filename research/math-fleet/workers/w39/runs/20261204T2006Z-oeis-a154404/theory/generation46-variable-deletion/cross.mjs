function cross(){
 let accepted=0, checked=0, inequalities=0;
 const pairs=[[0,1],[0,2],[1,2]], ds=3;
 // Independent full-support-only census: each edge absent or one forbidden ternary pair,
 // each singleton absent or one forbidden digit. All probability arithmetic is integral.
 for(let a=0;a<10;a++)for(let b=0;b<10;b++)for(let c=0;c<10;c++){
  const ev=[a,b,c],degree=[0,0,0];for(let i=0;i<3;i++)if(ev[i])for(const v of pairs[i])degree[v]++;
  for(let s=0;s<64;s++){
   const unary=[s&3,(s>>2)&3,(s>>4)&3];checked++;
   if(degree.some((d,v)=>4*d+6*(unary[v]>0)>9))continue;
   accepted++;
   let cnt=[];
   for(let m=0;m<8;m++){
    let good=0;
    for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++){
     const t=[x,y,z];if(t.some((v,i)=>!(m>>i&1)&&v!==0))continue;
     if(t.some((v,i)=>(m>>i&1)&&unary[i]===v+1))continue;
     if(pairs.some(([i,j],k)=>ev[k]&&(m>>i&1)&&(m>>j&1)&&3*t[i]+t[j]===ev[k]-1))continue;
     good++;
    }
    cnt[m]=good;
    for(let v=0;v<3;v++)if(m>>v&1){if(2*good<3*cnt[m^(1<<v)])throw Error("integer deletion count");inequalities++}
   }
   if(8*cnt[7]<27)throw Error("global count");
  }
 }
 let thresholds=0,cliqueChecks=0;
 for(const B of [4,8]){
  for(let degree=6;degree<=64;degree++){
   let t=BigInt(Math.ceil(4*B*degree/3)),D=BigInt(2*degree-2);
   if(3n*t<4n*BigInt(B*degree)||BigInt(B)*D**D<=3n*t*(D-1n)**(D-1n))throw Error("threshold comparison");
   thresholds++;
  }
  for(let N=2;N<=64;N++){
   const k=Array.from({length:N},(_,i)=>BigInt(4*B)*(1n<<BigInt(i))),den=k[N-1];
   const num=k.reduce((a,x)=>a+den/x,0n);
   if(6n*BigInt(B)*num>=3n*den)throw Error("geometric load bound");
   for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(i!==j){if(k[i]+k[j]<=k[j]||k[i]+k[j]<17n)throw Error("edge log comparison");cliqueChecks++}
  }
 }
 if(accepted===0||checked!==64000)throw Error("census");
 return {status:"PASS",checked,accepted,subset_inequalities:inequalities,regular_degree_thresholds:thresholds,geometric_edge_checks:cliqueChecks};
}
console.log(JSON.stringify(cross()));
