const replay = function replay(){
 const res={configurations:0,stars:0,physicalDetChecks:0,factorChecks:0,equalSpokeChecks:0,lightStars:0,residueViolations:0,zeroRadiusOrDeltaViolations:0,certificates:0,extraOverLightCount:0,failures:0};
 const pts=Array.from({length:16},(_,i)=>[i%4,Math.floor(i/4)]);
 const mods=[3,4,5,7,8,11], primes=[2,3,5,7,11];
 const mod=(x,m)=>((x%m)+m)%m;
 const disc=(u,v,w)=>2*(u*v+u*w+v*w)-u*u-v*v-w*w;
 function check(ids){
  const n=ids.length;res.configurations++;
  const D=ids.map(i=>ids.map(j=>(pts[i][0]-pts[j][0])**2+(pts[i][1]-pts[j][1])**2));
  const freq=new Map();for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)freq.set(D[i][j],(freq.get(D[i][j])||0)+1);
  const rare=[...freq.values()].filter(f=>f<=n).length;
  const coarse=mods.map(m=>{const c=Array(m).fill(0);for(const [v,f] of freq)c[mod(v,m)]+=f;return c});
  let certified=false,extra=false;
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
   if(a===b||a===c||a===d)continue;
   res.stars++;
   const t=D[a][b],s=D[a][c],r=D[a][d],u=D[b][c],v=D[b][d],w=D[c][d];
   const A=2*t,B=t+s-u,C=t+r-v,E=2*s,F=s+r-w,G=2*r;
   const det=A*E*G+2*B*C*F-A*F*F-E*C*C-G*B*B;
   if(det!==0)throw Error("physical determinant");res.physicalDetChecks++;
   const B0=2*t-u,C0=2*t-v,F0=2*t-w;
   const synthetic=A*A*A+2*B0*C0*F0-A*(F0*F0+C0*C0+B0*B0);
   const h=disc(u,v,w),gap=t*h-u*v*w;
   if(synthetic!==2*gap)throw Error("factor");res.factorChecks++;
   if(t===s&&t===r){res.equalSpokeChecks++;if(gap!==0)throw Error("equal-spoke gap")}
   for(let mi=0;mi<mods.length;mi++){
    const m=mods[mi],q=mod(t,m),counts=coarse[mi];
    if(counts[q]>n||mod(s,m)!==q||mod(r,m)!==q)continue;
    res.lightStars++;
    let bad=false;
    for(const p of primes){
     if((mod(t,p)===0||mod(h,p)===0)&&[u,v,w].every(x=>mod(x,p)!==0)){
      res.zeroRadiusOrDeltaViolations++;
      if(mod(gap,p)===0)throw Error("degenerate criterion");
     }
     if(mod(gap,p)!==0){res.residueViolations++;bad=true;}
    }
    if(bad){if(rare<2)throw Error("rarity");certified=true;if(counts.filter(x=>x>0&&x<=n).length<2)extra=true}
   }
  }
  if(certified)res.certificates++;if(extra)res.extraOverLightCount++;
 }
 function visit(start,ids,n){if(ids.length===n){check(ids);return;}for(let i=start;i<=16-(n-ids.length);i++)visit(i+1,ids.concat(i),n)}
 visit(0,[],5);visit(0,[],6);visit(0,[],7);
 return res;
};
console.log(JSON.stringify(replay()));
