function run(inputs){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b], N=([a,b])=>a*a+b*b;
 const alpha=(ps,t)=>ps.reduce((a,z,j)=>mul(a,((t>>j)&1)?conj(z):z),[1n,0n]);
 const out=[], vectors=[];
 for(const config of inputs){
  const {M,tags}=config, ps=config.primes.map(z=>z.map(BigInt)),m=BigInt(M),pp=ps.map(N);
  const box=[];for(let x=-m;x<=m;x++)for(let y=-m;y<=m;y++)box.push([2n*x+1n,2n*y]);
  const local=box.map(([a,b])=>[-b,a]);
  let checks=0,edges=0,packing=0,far=0,safeEdges=0,best=0,vecEdges=0,vecPairs=0,injective=0,maxFiber=0;
  for(let t of tags){
   let pin=alpha(ps,t),safe=new Set();
   const chosen=ps.map((z,j)=>((t>>j)&1)?conj(z):z);
   for(let s of tags){
    let beta=alpha(ps,s),D=ps.map((z,j)=>j).filter(j=>((t^s)>>j)&1),P=D.reduce((a,j)=>a*pp[j],1n);
    let bad=pp.map(()=>0), good=0, labels=new Set();
    for(let b of local){
     let w=mul(beta,b),d=N(pin)+N(w)-2n*(pin[0]*w[0]+pin[1]*w[1]);edges++;
     let eligible=true;
     for(let j=0;j<ps.length;j++){
      if(D.includes(j)){let val=(chosen[j][1]*b[0]-chosen[j][0]*b[1])%pp[j]===0n;
       if(val)bad[j]++;if((d%pp[j]===0n)!==val)throw Error("support");eligible&&=!val;
      }else if(d%pp[j]!==0n)throw Error("agreement");checks++;
     }
     if(eligible){good++;labels.add(d)}
    }
    for(let j of D){let p=pp[j],l=BigInt(bad[j])*p-4n*m*m-2n*p;
     if(l>0n&&l*l>32n*m*m*p)throw Error("tile");if(p>13n*m*m&&bad[j]!==0)throw Error("large prime");packing++;
    }
    if(good<local.length-bad.reduce((a,b)=>a+b,0))throw Error("union");
    if(P>8n*m*m){far++;safeEdges+=good;if(labels.size!==good)throw Error("pin");for(let d of labels){if(safe.has(d))throw Error("word");safe.add(d)}}
    // Verify the arbitrary-mask vector-fiber cap on complete tag pair boxes.
    let u=[1n,0n];for(let j of D)u=mul(u,chosen[j]);
    const v=conj(u), X=box.map(z=>mul(u,z)),Y=local.map(z=>mul(v,z)),F=new Map();
    let mf=0;
    for(let [a,b] of X)for(let [c,d] of Y){
     let z=[a-c,b-d];if(N(z)>52n*m*m*P)throw Error("norm cap");
     let k=z.join(","),f=(F.get(k)||0)+1;F.set(k,f);if(f>mf)mf=f;vecEdges++;
    }
    let l=BigInt(mf-1)*P-8n*m*m;if(l>0n&&l*l>32n*m*m*P)throw Error("vector packing");
    if(P>8n*m*m){if(mf!==1)throw Error("vector injection");injective++}
    vecPairs++;if(mf>maxFiber)maxFiber=mf;
   }
   if(safe.size>best)best=safe.size;
  }
  out.push({M,tags,prime_checks:checks,center_tag_edges:edges,packing_checks:packing,far_pairs:far,safe_edges:safeEdges,best_pin_lower:best});
  vectors.push({M,tags,vector_edges:vecEdges,tag_pairs:vecPairs,injective_pairs:injective,max_vector_fiber:maxFiber});
 }
 return {out,vectors};
}
const fs=require("fs"); const r=run(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))); console.log(JSON.stringify(r.out)); console.error(JSON.stringify(r.vectors));
