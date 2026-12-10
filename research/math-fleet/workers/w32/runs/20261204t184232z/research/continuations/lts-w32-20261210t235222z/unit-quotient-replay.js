const fs=require('node:fs');
function replayUnitQuotient(data) {
 const mod=(x,p)=>(x%p+p)%p, abs=x=>x<0n?-x:x, gcd=(a,b)=>b?gcd(b,a%b):abs(a);
 function inv(a,p){for(let x=1n;x<p;x++)if(mod(a*x,p)===1n)return x;throw Error("inverse")}
 const check=(x,m)=>{if(!x)throw Error(m)};
 function run(row,shifts,scale,expected){
  const fs=row.F.map(x=>x.map(BigInt)),ps=row.P.map(BigInt),q=BigInt(row.Q),L=row.L,m=2**fs.length,ax=[],by=[];
  const roots=[];
  for(let h=0;h<m;h++){
   let a=1n,b=0n,R=0n,t=[];
   for(let j=0;j<fs.length;j++){
    const [c,d0]=fs[j],d=(h&(1<<j))?-d0:d0,p=ps[j];
    const rt=mod(-c*inv(d,p),p),q0=q/p;
    R-=rt*q0*inv(q0,p);t.push(rt);
    [a,b]=[a*c-b*d,a*d+b*c];
   }
   R=mod(R,q);roots.push({a,b,t});
   for(let j=1;j<=L;j++){
    let x=R+q*(BigInt(shifts[h])+BigInt(j));
    ax.push({h,x:a*x-b,y:b*x+a});by.push({h,x:scale*(a*x+b),y:scale*(b*x-a)});
   }
  }
  check(new Set([...ax,...by].map(z=>z.x+","+z.y)).size===2*m*L,"disjoint");
  let vals=new Set(),edges=0,radius=0n,g=0n,allSupports=new Set(),fiberMax=0,oneSided=0,rational=0,unit=0,divisorChecks=0,zeroDetectChecks=0,conditionalMax=0,allRowLower=Infinity,weightedChecks=0,nonUnitPins=0;
  for(const p of [...ax,...by]){let d=p.x*p.x+p.y*p.y;if(d>radius)radius=d}
  for(const b of by){
   check(b.x%q===0n&&b.y%q===0n,"integer quotient");
   const x=b.x/q,y=b.y/q,classes=ps.map((p,j)=>{const t=roots[0].t[j],u=mod(x+t*y,p),v=mod(x-t*y,p);return u===0n&&v===0n?"Z":u===0n||v===0n?"O":"U"});
   const qu=ps.reduce((a,p,j)=>classes[j]==="U"?a*p:a,1n),qz=ps.reduce((a,p,j)=>classes[j]==="Z"?a*p:a,1n);
   let zmask=0,omask=0;classes.forEach((c,j)=>{if(c==="Z")zmask|=1<<j;if(c==="O")omask|=1<<j});
   oneSided+=classes.filter(x=>x==="O").length;rational+=classes.filter(x=>x==="Z").length;unit+=classes.filter(x=>x==="U").length;
   if(classes.some(x=>x!=="U"))nonUnitPins++;
   const residueGroups=new Map(),lineResidue=new Map(),lineVals=new Map();
   for(const a of ax){
    let d=(a.x-b.x)**2n+(a.y-b.y)**2n;check(d%q===0n&&d>0n,"integer positive label");d/=q;vals.add(d);g=gcd(g,d);edges++;
    let mask=0;for(let j=0;j<ps.length;j++){
     const p=ps[j],t=roots[a.h].t[j],z=mod(x+t*y,p);
     check((d%p===0n)===(z===0n),"zero detection");zeroDetectChecks++;if(d%p===0n)mask|=1<<j;
    }allSupports.add(mask);
    let res=mod(d,q);if(lineResidue.has(a.h))check(lineResidue.get(a.h)===res,"constant residue");else{lineResidue.set(a.h,res);let v=residueGroups.get(res)||[];v.push(a.h);residueGroups.set(res,v)}
    let vv=lineVals.get(a.h)||new Set();vv.add(d);lineVals.set(a.h,vv);
   }
   const pinned=new Set();for(const v of lineVals.values()){check(v.size>=Math.ceil(L/2),"line fiber");for(const d of v)pinned.add(d)}allRowLower=Math.min(allRowLower,pinned.size);
   let zcount=classes.filter(c=>c==="Z").length;check(pinned.size>=m*L/(8*2**zcount),"pinned palette");
   for(const hs of residueGroups.values()){
    fiberMax=Math.max(fiberMax,hs.length);check(hs.length<=4*2**zcount,"conditional fiber");
    if(qu>1024n*qz**3n){check(hs.length<=4,"weighted five");weightedChecks++}
    const groups=new Map();for(const h of hs)groups.set(h&zmask,(groups.get(h&zmask)||0)+1);
    conditionalMax=Math.max(conditionalMax,...groups.values());check([...groups.values()].every(x=>x<=4),"conditioned");
    for(let i=0;i<hs.length;i++)for(let k=0;k<i;k++){
     const h=hs[i],g=hs[k];check(((h^g)&omask)===0,"one-sided bit detection");
     let mu=1n,e=1n,dr=1n,di=0n;
     for(let j=0;j<ps.length;j++){if((h^g)&(1<<j)){const [a,b0]=fs[j],b=h&(1<<j)?-b0:b0;[dr,di]=[dr*a-di*b,di*a+dr*b];e*=ps[j]}else if(classes[j]==="U")mu*=ps[j]}
     check(di!==0n&&2n*di%mu===0n&&mu*mu<=4n*e,"weighted divisor bound");divisorChecks++;
    }
   }
  }
  if(expected){check(vals.size===expected.K&&g===BigInt(expected.gcd)&&radius===BigInt(expected.rawRadiusSquared),"exact committed count/gcd/radius")}
  return {K:vals.size,gcd:String(g),radius:String(radius),subperiod:radius<q**4n,edges,allSupports:[...allSupports].sort((a,b)=>a-b),fiberMax,conditionalMax,nonUnitPins,oneSided,rational,unit,divisorChecks,zeroDetectChecks,weightedChecks,minPinnedPalette:allRowLower};
 }
 const results=[],scaled=[];
 for(const row of data)if(row.constructed){
  const c=run(row,row.shifts,1n,row.constructed),ctrl=run(row,Array(row.n/row.L).fill(0),1n,row.control);
  results.push({Q:row.Q,n:row.n,L:row.L,constructed:c,control:ctrl});
  if(row.L===4 && row.P.length>=3){
   const p=BigInt(row.P[0]),q=p*BigInt(row.P[1]);for(const d of [p,q])scaled.push({Q:row.Q,n:row.n,L:row.L,scale:String(d),result:run(row,row.shifts,d,null)})
  }
 }
 return {results,scaled};
}
console.log(JSON.stringify(replayUnitQuotient(JSON.parse(fs.readFileSync(process.argv[2]||'unit-quotient.json','utf8'))),null,2));
