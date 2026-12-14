function independentReplay(data,coords){
 const mod=(a,p)=>(a%p+p)%p;
 const root=p=>{for(let t=0;t<p;t++)if(mod(t*t+t+1,p)===0)return [t,p-1-t];throw Error("root")};
 const pop=x=>x===0?0:1+pop(x&(x-1));
 // Rigorous integer check for floor((1+2sqrt(r2/Q))^2).
 const cap=(r2,Q)=>{
  const q=BigInt(Q),r=BigInt(r2);
  const valid=m=>{const v=BigInt(m-1)*q-4n*r;return v<=0n||v*v<=16n*r*q;};
  let m=1;while(valid(m+1))m++;return m;
 };
 let edges=0,pinSubsetTests=0,strictPackingTests=0,actualTagChecks=0,localCorrelationChecks=0,localDegreeChecks=0;
 const replay=[],local=[];
 const params=new Set(data.rows.filter(x=>!x.skipped).flatMap(x=>x.ps.map(p=>p+","+x.q)));
 for(const key of params){
  const [p,q]=key.split(",").map(Number),C=[];
  for(let u=0;u<p;u++)for(let v=0;v<p;v++)if((u<q)!==(v<q))C.push([u,v]);
  const M=new Int32Array(p*p);
  for(const [u,v] of C){
   let count=0;
   for(const [a,b] of C){M[mod(a-u,p)*p+mod(b-v,p)]++;if(u===a||v===b)count++;}
   if(count!==p-1)throw Error("degree");localDegreeChecks++;
  }
  for(let x=0;x<p;x++)for(let y=0;y<p;y++){
   let a=0,b=0;for(let u=0;u<q;u++){if(mod(u+x,p)<q)a++;if(mod(u+y,p)<q)b++;}
   const f=2*q*q+(p-4*q)*(a+b)+4*a*b;
   if(f!==M[x*p+y])throw Error("correlation");localCorrelationChecks++;
  }
  local.push({p,q,vertices:C.length,degree:p-1,shifts:p*p});
 }
 for(const {id,A,B} of coords){
  const row=data.rows[id],{ps,q,n,shift,P,maxRadiusSq}=row,bn=ps.length,N=1<<bn;
  const rs=ps.map(root);
  const classify=([x,y])=>ps.map((p,j)=>{
   let u=mod(x+rs[j][0]*y-shift*(j+1),p),v=mod(x+rs[j][1]*y+shift*(2*j+1),p);
   if((u<q)===(v<q))throw Error("not strip");
   return u<q?[0,u,v]:[1,v,u];
  });
  const AC=A.map(classify),BC=B.map(classify),tagCounts=new Map;
  for(const a of [...AC,...BC]){const tag=a.map(([s,t])=>s+":"+t).join(";");tagCounts.set(tag,(tagCounts.get(tag)||0)+1);}
  for(const v of tagCounts.values()){if(v>cap(maxRadiusSq,P))throw Error("tag capacity");actualTagChecks++;}
  const pprod=Array.from({length:N},(_,s)=>ps.reduce((v,p,j)=>s&(1<<j)?v*p:v,1));
  const caps=pprod.map(v=>cap(maxRadiusSq,P*v));
  const bounds=Array.from({length:N},(_,s)=>{
   let sum=0;for(let e=s;;e=(e-1)&s){sum+=(q-1)**pop(e)*caps[e];if(!e)break;}
   return (2*q)**(bn-pop(s))*sum;
  });
  const coarse=Array.from({length:N},(_,s)=>(2*q)**(bn-pop(s))*q**pop(s)*caps[0]);
  const dset=new Set,hist=Array(bn+1).fill(0), masks=Array(N).fill(0);let minPin=n,maxPin=0;
  function side(X,Y,XC,YC,doCount){
   for(let i=0;i<n;i++){
    const bymask=Array(N).fill(0),pin=new Map;
    for(let j=0;j<n;j++){
     const x=BigInt(X[i][0])-BigInt(Y[j][0]),y=BigInt(X[i][1])-BigInt(Y[j][1]),d=Number((x+y)*(x+y)-3n*x*y);
     let mask=0;for(let k=0;k<bn;k++)if(d%ps[k]===0){
      mask|=1<<k;
      const [s,o,f]=XC[i][k],[t,v,g]=YC[j][k];
      if(s!==t||(o!==v&&f!==g))throw Error("divisor classification");
     }
     bymask[mask]++;pin.set(d,(pin.get(d)||0)+1);
     if(doCount){dset.add(d);hist[pop(mask)]++;masks[mask]++;edges++;}
    }
    if(doCount){minPin=Math.min(minPin,pin.size);maxPin=Math.max(maxPin,...pin.values());}
    for(let s=0;s<N;s++){
     let actual=0;for(let m=0;m<N;m++)if((s&m)===s)actual+=bymask[m];
     if(actual>bounds[s])throw Error("packing bound");pinSubsetTests++;
     if(bounds[s]<Math.min(n,coarse[s]))strictPackingTests++;
    }
   }
  }
  side(A,B,AC,BC,true);side(B,A,BC,AC,false);
  if(dset.size!==row.K||hist.some((x,i)=>x!==row.hist[i])||masks.some((x,i)=>x!==(row.maskHist[i]||0))||minPin!==row.minPin||maxPin!==row.largestPin)throw Error("replay mismatch");
  let h=2166136261>>>0;for(const d of [...dset].sort((a,b)=>a-b))h=Math.imul(h^d,16777619)>>>0;
  if(h.toString(16)!==row.digest)throw Error("digest");
  replay.push({id,n,K:dset.size,digest:h.toString(16),tagCount:tagCounts.size,maxTagOccupancy:Math.max(...tagCounts.values()),baseCap:caps[0],fullCoverCap:bounds[N-1],coarseFullCoverCap:coarse[N-1],maxActualFullCover:masks[N-1]});
 }
 return {edges,pinSubsetTests,strictPackingTests,actualTagChecks,localCorrelationChecks,localDegreeChecks,local,replay};
}
const fs=require('fs'); console.log(JSON.stringify(independentReplay(JSON.parse(fs.readFileSync('results.json')),JSON.parse(fs.readFileSync('coordinates.json'))),null,2));
