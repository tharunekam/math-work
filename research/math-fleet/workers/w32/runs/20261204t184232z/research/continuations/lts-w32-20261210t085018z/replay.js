function replay(rows,prior){
 const gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a},mod=(a,p)=>(a%p+p)%p,check=(x,s)=>{if(!x)throw Error(s)},norm=([x,y])=>x*x+y*y;
 let results=[],pairs=0,primeChecks=0,pointChecks=0;
 for(const r of rows){
  let prev=prior.find(s=>s.optimized.n===r.n&&!s.code),ps=r.blocks.flat(),q=ps.reduce((x,p)=>x*BigInt(p),1n),roots=ps.map(p=>{let P=BigInt(p),a=1,b=0;for(;a*a<p;a++){let d=p-a*a;b=Math.floor(Math.sqrt(d));if(b*b===d)break}check(a*a+b*b===p,"prime representation");let i=1n;while(BigInt(a)*i%P!==1n)i++;return mod(BigInt(b)*i,P)});
  let off=0,indices=r.blocks.map(b=>{let k=off;off+=b.length;return k});
  let configurations=[["previous",prev.optimized.points,prev.optimized.K],["clustered",r.points,r.final]];
  for(const [name,pts,K] of configurations){
   let A=pts.map(a=>a.z.map(BigInt)),B=A.map(([x,y])=>[-x,-y]),n=A.length,X=A.reduce((m,z)=>norm(z)>m?norm(z):m,0n);
   check(n===r.n&&new Set([...A,...B].map(String)).size===2*n,"disjoint");check(X===BigInt(r.X)&&X<q*q&&q===BigInt(r.q),"radius");
   let T=A.map((z,i)=>r.blocks.map((b,j)=>{let omit=b.map((p,l)=>mod(z[1]-roots[indices[j]+l]*z[0],BigInt(p))!==0n?l:-1).filter(x=>x>=0);pointChecks+=b.length;check(omit.length===1&&omit[0]===pts[i].t[j],"point type");return omit[0]}));
   let counts=[0,0,0,0];T.forEach(t=>counts[t.at(-1)%4]++);check(counts.join()===r.quotas.join(),"quotas");
   check(r.blocks.every((b,j)=>new Set(T.map(t=>t[j])).size===b.length),"full projections");
   const hot=T.map(t=>t.reduce((m,v,j)=>m+3n**BigInt(indices[j]+v),0n));
   let palette=new Set(),profToLabel=new Map(),labelToProf=new Map(),profileEncoding=new Map(),encodingProfile=new Map(),clean=new Set(),vectors=new Set(),pinMin=n,pinMax=0,g=0n,opposite=Array(r.targets.length).fill(0);
   for(let i=0;i<n;i++){let pin=new Set();for(let j=0;j<n;j++){
     let v=[A[i][0]-B[j][0],A[i][1]-B[j][1]],L=norm(v),label=L.toString(),profile=T[i].map((x,h)=>[Math.min(x,T[j][h]),Math.max(x,T[j][h])].join(":")).join("|"),h=(hot[i]+hot[j]).toString(),isClean=true;
     check(L>0n,"positive");pairs++;pin.add(label);palette.add(label);vectors.add(v.join());g=gcd(g,L);
     if(profileEncoding.has(profile))check(profileEncoding.get(profile)===h,"profile -> encoding");else profileEncoding.set(profile,h);
     if(encodingProfile.has(h))check(encodingProfile.get(h)===profile,"encoding -> profile");else encodingProfile.set(h,profile);
     if(!profToLabel.has(profile))profToLabel.set(profile,new Set());profToLabel.get(profile).add(label);
     if(!labelToProf.has(label))labelToProf.set(label,new Set());labelToProf.get(label).add(profile);
     for(let k=0;k<r.blocks.length;k++)for(let l=0;l<r.blocks[k].length;l++){let ix=indices[k]+l,p=BigInt(ps[ix]),omitted=T[i][k]===l||T[j][k]===l;
       check((mod(v[1]-roots[ix]*v[0],p)===0n)===!omitted,"chosen-side coverage");
       if(!omitted)check(L%p===0n,"norm cover");else if(L%p===0n)isClean=false;
       primeChecks++;
     }
     for(let z=0;z<r.targets.length;z++){let p=r.targets[z],ix=ps.indexOf(p),P=BigInt(p),opp=mod(v[1]+roots[ix]*v[0],P)===0n;let expected=(((T[i].at(-1)^T[j].at(-1))>>z)&1)!==0;check(opp===expected,"opposite target");if(opp)opposite[z]++}
     if(isClean)clean.add(profile);
   }pinMin=Math.min(pinMin,pin.size);pinMax=Math.max(pinMax,pin.size)}
   check(g===1n&&palette.size===K,"primitive or palette");let V=profToLabel.size;
   check(BigInt(V)**2n>=BigInt(n)**3n,"weaker hypercube lower bound");check(clean.size<=K,"clean injectivity");
   let maxProfiles=Math.max(...Array.from(labelToProf.values(),s=>s.size));let incidence=Array.from(labelToProf.values(),s=>s.size).reduce((a,b)=>a+b,0);
   results.push({n,name,K,V,vectors:vectors.size,cleanProfiles:clean.size,dirtyOnlyProfiles:V-clean.size,maxProfilesPerLabel:maxProfiles,maxLabelsPerProfile:Math.max(...Array.from(profToLabel.values(),s=>s.size)),profileLabelIncidences:incidence,pinMin,pinMax,opposite,oneHotCodes:encodingProfile.size,X:X.toString(),gcd:g.toString()});
  }
 }
 return {results,pairs,primeChecks,pointChecks}
}
const fs=require('fs');
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8')),JSON.parse(fs.readFileSync(process.argv[3],'utf8'))),null,2));
