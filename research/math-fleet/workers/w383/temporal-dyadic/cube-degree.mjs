function matchAudit(K){
 const N=2**K,M=BigInt(N),row=[1n<<M],center=new Uint8Array(N),live=new Uint8Array(N).fill(1),degree=new Uint16Array(N);
 for(let t=0;t<N;t++){let a=row[t];center[t]=Number((a>>M)&1n);row.push((a<<1n)^(a|(a>>1n)));}
 let v=row.slice(0,-1).map(a=>a&(a>>1n)),out=[],remaining=N;
 for(let k=0;k<K;k++){const h=2**k,H=BigInt(h);let available=0,matched=0,disagreement=0;
   for(let lo=0;lo<N;lo+=2*h)for(let r=0;r<h;r++){const t=lo+r,u=t+h;
    const delta=Number(((v[t]>>M)^(row[t]>>(M-H))^(row[t]>>(M+H)))&1n);
    if(delta!==(center[t]^center[u]))throw Error('uncertified pair '+k+' '+t);
    disagreement+=delta;degree[t]+=delta;degree[u]+=delta;
    if(live[t]&&live[u]){available++;if(delta){live[t]=0;live[u]=0;matched++;}}
   }remaining-=2*matched;
   let residualSigned=0;for(let i=0;i<N;i++)if(live[i])residualSigned+=center[i]?1:-1;
   out.push({k,width:2*h,differentBeforeMask:disagreement,eligibleEdges:available,matchedEdges:matched,remaining,residualSigned});
   if(k+1<K){let next=[];for(let t=0;t+2*h<=N;t++){let a=v[t];next.push(v[t+h]^(a<<H)^a^(a>>H));}v=next;}
 }
 let hist=Array(K+1).fill(0),mean2=0,abs=0,flux=0,maxflux=0,signed=0,maxsigned=0;
 for(let t=0;t<N;t++){let d=degree[t],s=center[t]?1:-1;hist[d]++;mean2+=(K-2*d)**2;abs+=Math.abs(K-2*d);flux+=s*d;signed+=s;maxflux=Math.max(maxflux,Math.abs(flux));maxsigned=Math.max(maxsigned,Math.abs(signed));}
 if(flux!==0||maxflux>N-1||K*maxsigned>abs+2*(N-1))throw Error('prefix degree proof');
 return {K,N,stages:out,histogram:hist,doubledDegreeSquaredError:mean2,doubledDegreeAbsError:abs,maxAbsolutePrefixFlux:maxflux,completeSignedExcess:signed,maxAbsolutePrefixExcess:maxsigned};
}

const results=[];
for(let k=5;k<=15;k++) results.push(matchAudit(k));
console.log(JSON.stringify(results,null,2));
