const construction = function construction(){
 const mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):a,norm=(a,b)=>a[0]*a[0]+a[1]*a[1]+b[0]*b[0]+b[1]*b[1]-2*(a[0]*b[0]+a[1]*b[1]),mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 let seed=987654321;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 const scopes=[];
 for(const blocks of [[[5,13],[41,53]],[[5,17],[73,89]],[[5,13],[41,53],[101,109]]]){
  let primes=blocks.flat(),P=primes.reduce((a,b)=>a*b,1);
  const data=primes.map(p=>{let s=1;while(s*s%p!==p-1)s++;let g;for(let x=-Math.floor(Math.sqrt(p));x<=Math.sqrt(p);x++)for(let y=-Math.floor(Math.sqrt(p));y<=Math.sqrt(p);y++)if(x*x+y*y===p&&mod(x+s*y,p)===0)g=[x,y];let q=P/p,i=1;while(mod(q*i,p)!==1)i++;return {p,s,g,c:BigInt(q)*BigInt(i)}});
  let g=data.reduce((a,d)=>mul(a,d.g),[1,0]);if(norm(g,[0,0])!==P)throw Error("norm");
  for(const n of [8,16,32,64,128]){
   let trials=[];
   for(let trial=0;trial<10;trial++){
    let values=data.map(d=>[rand()%d.p,0]).map(([a],j)=>[a,mod(a+1+rand()%(data[j].p-1),data[j].p)]);
    let sets=[];
    for(let color=0;color<2;color++){
     let pool=[];for(let tag=0;tag<2**blocks.length;tag++){
      let bits=data.map((_,j)=>((tag>>(j>>1))&1)^((j%2)*color));
      let x=Number(data.reduce((a,d,j)=>a+d.c*BigInt(values[j][bits[j]]),0n)%BigInt(P));
      let u=Math.round(x*g[0]/P),v=Math.round(-x*g[1]/P);let h=mul(g,[u,v]),base=[x-h[0],-h[1]];
      let candidates=[];let L=Math.ceil(Math.sqrt(n))+2;
      for(let a=-L;a<=L;a++)for(let b=-L;b<=L;b++){let z=mul(g,[a,b]),pt=[base[0]+z[0],base[1]+z[1]];candidates.push(pt)}
      candidates.sort((a,b)=>norm(a,[0,0])-norm(b,[0,0])||a[0]-b[0]||a[1]-b[1]);pool.push(...candidates.slice(0,n/(2**blocks.length)));
     }sets.push(pool);
    }
    const [A,B]=sets,h=new Map;let maskCounts={};
    for(const a of A)for(const b of B){let d=norm(a,b);h.set(d,(h.get(d)||0)+1);let mask=blocks.map(bl=>bl.map(p=>d%p===0?1:0).join("")).join("/");maskCounts[mask]=(maskCounts[mask]||0)+1}
    let palette=[...h].sort((a,b)=>a[0]-b[0]),divisor=palette.reduce((a,[d])=>gcd(a,d),0);
    trials.push({trial,values,A,B,palette,divisor,maskCounts,height:Math.max(...[...A,...B].map(a=>norm(a,[0,0])))});
   }
   trials.sort((a,b)=>a.palette.length-b.palette.length||a.height-b.height);
   scopes.push({blocks,n,P,g,slots:data.map(({p,s})=>({p,s})),allTrialSummaries:trials.map(({trial,palette,divisor,height,maskCounts})=>({trial,k:palette.length,divisor,height,maskCounts})),best:trials[0]});
  }
 }
 return scopes;
};
const independentReview = function independentReview(scopes){
 let pairCount=0,entryCount=0,slotChecks=0;let summary=[];
 for(const s of scopes){let {A,B,values,palette,divisor,maskCounts}=s.best;let uniq=new Set([...A,...B].map(z=>z.join(",")));if(A.length!==s.n||B.length!==s.n||uniq.size!==2*s.n)throw Error("size");
 for(let color=0;color<2;color++)for(const pt of [A,B][color]){let bits=s.slots.map(({p,s},j)=>{let u=((pt[0]+s*pt[1])%p+p)%p;let t=values[j].indexOf(u);if(t<0)throw Error("slot");slotChecks++;return t});for(let j=0;j<bits.length;j+=2)if((bits[j]^bits[j+1])!==color)throw Error("color tag")}
 let h=new Map,masks={};for(const a of A)for(const b of B){let x=BigInt(a[0]-b[0]),y=BigInt(a[1]-b[1]),d=x*x+y*y;let mask=s.blocks.map(bl=>bl.map(p=>d%BigInt(p)===0n?1:0).join("")).join("/");if(mask.split("/").some(v=>!v.includes("1")))throw Error("uncovered");masks[mask]=(masks[mask]||0)+1;let q=Number(d);h.set(q,(h.get(q)||0)+1);pairCount++}
 let hp=[...h].sort((a,b)=>a[0]-b[0]);if(JSON.stringify(hp)!==JSON.stringify(palette))throw Error("palette");for(let k of Object.keys(masks))if(masks[k]!==maskCounts[k])throw Error("mask");
 let g=0;for(let [d] of hp){let x=g;while(d){[x,d]=[d,x%d]}g=x}if(g!==divisor)throw Error("gcd");entryCount+=hp.length;
 summary.push({blocks:s.blocks,n:s.n,k:hp.length,g,maskTypes:Object.keys(masks).length,coefficient:hp.length*Math.sqrt(Math.log(s.n))/s.n});
 }return {scopes:scopes.length,pairCount,entryCount,slotChecks,primitive:summary.filter(x=>x.g===1).length,summary}
};
const results=construction(); const review=independentReview(results); console.log(JSON.stringify({results,review},null,2));
