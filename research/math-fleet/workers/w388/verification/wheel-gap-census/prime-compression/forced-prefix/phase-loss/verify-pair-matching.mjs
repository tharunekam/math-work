function pairedSamples(){
  let state=0x43e6875f>>>0;
  function draw(p){let a;const bound=4294967295-(4294967295%p);do {state^=state<<13;state^=state>>>17;state^=state<<5;a=(state>>>0)-1;}while(a>=bound);return a%p;}
  const all=[];
  for(let d=2;d<=2003;++d)if(!all.some(p=>p*p<=d&&d%p===0))all.push(d);
  const results=[];
  for(const x of [251,503,1009,2003])for(const alpha of [.41,.43,.45,.47]){
    const u=Math.floor(alpha*x),old=all.filter(p=>p<=u),later=all.filter(p=>u<p&&p<=x),r=later.length,q0=later[0],end=4*q0;
    const heights=[],plain=[],witnesses=[];let maxNodes=0,censored=0,indeterminate=0;
    for(let trial=0;trial<24;++trial){
      const hit=new Uint8Array(end+1),v=[];
      for(const p of old){const a=draw(p);v.push(a);for(let t=a||p;t<=end;t+=p)hit[t]=1;}
      const sites=[];for(let t=1;t<=end;++t)if(!hit[t])sites.push(t);
      const first=sites[r]===undefined?end:sites[r]-1;
      function feasible(H){
        const points=sites.filter(n=>n<=H),d=points.length-r;
        if(d<=0)return true;
        const groups=[],ids=new Map();
        const flag=n=>{if(!ids.has(n))ids.set(n,1n<<BigInt(ids.size));return ids.get(n);};
        for(const q of later){
          if(2*q>=H)break;
          const choices=[];
          for(const a of points){const b=a+2*q;if(b>H)break;if(!hit[b])choices.push(flag(a)|flag(b));}
          if(choices.length)groups.push(choices);
        }
        if(groups.length<d||ids.size<2*d)return false;
        groups.sort((a,b)=>a.length-b.length);
        let calls=0;const failed=new Set();
        function solve(i,used,need){
          ++calls;if(calls>150000)throw Error("capped");
          if(need===0)return true;
          if(groups.length-i<need)return false;
          const id=i+","+need+","+used.toString(16);
          if(failed.has(id))return false;
          for(const e of groups[i])if((e&used)===0n&&solve(i+1,used|e,need-1))return true;
          if(solve(i+1,used,need))return true;
          failed.add(id);return false;
        }
        try{let feasible=solve(0,0n,d);maxNodes=Math.max(maxNodes,calls);return feasible;}
        catch(e){if(e.message==="capped")return null;throw e;}
      }
      let lo=first,hi=end+1,unknown=false;
      while(lo+1<hi){
        const mid=(lo+hi)>>1,ok=feasible(mid);
        if(ok===null){unknown=true;break;}
        if(ok)lo=mid;else hi=mid;
      }
      if(unknown){++indeterminate;continue;}
      if(lo===end)++censored;
      heights.push(lo);plain.push(first);
      if(!witnesses.length&&lo>first)witnesses.push({trial,oldResidues:v,certifiedHeight:lo,singletonHeight:first});
    }
    const c=Math.exp(-.5772156649015329),formula=(1+c-(1+3*c)*alpha)/(c*c);
    results.push({x,u,alpha,r,trialCount:24,exactCount:heights.length-censored,atLeastCap:censored,nodeLimitCount:indeterminate,maxUncappedNodes:maxNodes,meanCertifiedHeight:heights.reduce((a,b)=>a+b,0)/heights.length,
      meanSingletonHeight:plain.reduce((a,b)=>a+b,0)/plain.length,
      improvementCount:heights.filter((h,i)=>h>plain[i]).length,theoreticalAsymptoticHeightOverX:formula,firstImprovement:witnesses});
  }
  return results;
}

console.log(JSON.stringify(pairedSamples(),null,2));
