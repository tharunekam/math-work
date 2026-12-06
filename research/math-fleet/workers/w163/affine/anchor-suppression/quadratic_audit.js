"use strict";
function quadraticAudit(){
  let seed=163062; function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
  function dot(x,y){let z=x&y,p=0;while(z){p^=1;z&=z-1}return p;}
  function rank(xs,m){let b=Array(m).fill(0),r=0;for(let x of xs)for(let i=m-1;i>=0&&x;i--)if(x&(1<<i)){if(b[i])x^=b[i];else{b[i]=x;r++;break}}return r;}
  const out={quadraticMaps:0,rankOneMaps:0,exactSuppressionMaps:0,localRankChecks:0,highLocalRanks:0,maxRankAtLeastSeven:0,directions:0,badDirections:0,planeChecks:0,rankBarrierKernelPairs:0};
  const ck=(x,m)=>{if(!x)throw Error(m)};
  for(let m=2;m<=8;m++){
    const N=1<<m, mask=N-1;
    for(let rep=0;rep<28;rep++){
      const terms=rep<8?1:2+((rep*3)%19);
      let pairs=[];for(let j=0;j<terms;j++)pairs.push([(rnd()>>>16)&mask,(rnd()>>>16)&mask]);
      const l=Array.from({length:N},(_,u)=>pairs.reduce((v,[la,mu])=>v^((dot(la,u)^1)&&dot(mu,u)?la:0),0));
      const D=(u,v)=>l[u]^l[v]^l[u^v];
      out.quadraticMaps++;if(rep<8)out.rankOneMaps++;
      let maxr=0,high=0,orderedBad=0;
      for(let u=0;u<N;u++){
        ck(!dot(l[u],u),"diagonal");
        let vals=[],bad=0;
        for(let v=0;v<N;v++){
          let d=D(u,v);
          vals.push(d);
          if(d&&!dot(d,u)&&!dot(d,v))bad++;
          let expected=0;
          for(let i=0;i<m;i++)if(v&(1<<i))expected^=D(u,1<<i);
          ck(expected===d,"bilinearity");
        }
        const rr=rank(vals,m);out.localRankChecks++;maxr=Math.max(maxr,rr);orderedBad+=bad;
        if(rr>=4){high++;out.highLocalRanks++;ck(bad>=N/16,"quantitative local obstruction")}
      }
      if(maxr>=7){out.maxRankAtLeastSeven++;ck(high>=N/2&&orderedBad>=N*N/32,"quantitative global obstruction")}
      const f=Array.from({length:N},()=>rnd()>>>31);f[0]=0;
      function g(x,y){const a=x^y;return f[a]^dot(l[a],x)}
      function tri(x,y,z){return g(x,y)^g(x,z)^g(y,z)}
      let defects=[],badDirs=0;
      for(let u=1;u<N;u++)for(let v=u+1;v<N;v++){
        let w=u^v;if(w<=v)continue;
        const d=D(u,v),constant=!dot(d,u)&&!dot(d,v),c=f[u]^f[v]^f[w]^dot(l[w],u);
        defects.push(d);out.directions++;
        if(d&&constant){out.badDirections++;badDirs++}
        if(rep===0||rep===8||rep===27){
          let matched=0,cosets=0;
          for(let x=0;x<N;x++){
            if(x!==Math.min(x,x^u,x^v,x^w))continue;
            const a=x^u,b=x^v,z=x^w;
            const faces=[tri(x,a,b),tri(x,a,z),tri(x,b,z),tri(a,b,z)];
            ck(faces[0]===(c^dot(d,x)),"translation formula");
            ck((new Set(faces).size===1)===constant,"constant criterion");
            if(faces.every(y=>y===0))matched++;
            cosets++;out.planeChecks++;
          }
          if(d&&constant)ck(matched*2===cosets,"half bad cosets");
          if(!d)ck(matched===(c?0:cosets),"fixed constant cosets");
          if(!constant)ck(!matched,"nonconstant cosets");
        }
      }
      ck(orderedBad===6*badDirs,"directions vs ordered bases");
      const global=rank(defects,m);
      ck(global<=2*maxr*maxr,"global rank bound");
      if(rep<8)ck(badDirs===0,"rank-one exact construction");
      if(!badDirs){
        out.exactSuppressionMaps++;ck(maxr<=3&&global<=18,"exact quadratic barrier");
        let H=[];for(let u=0;u<N;u++)if(defects.every(d=>!dot(d,u)))H.push(u);
        ck(H.length===2**(m-global),"annihilator size");
        for(const u of H)for(const v of H){ck(D(u,v)===0,"linearity on annihilator");out.rankBarrierKernelPairs++}
      }
    }
  }
  return out;
}
console.log(JSON.stringify(quadraticAudit()));
