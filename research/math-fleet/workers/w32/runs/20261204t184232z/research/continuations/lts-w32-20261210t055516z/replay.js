const replay=function replay(weak,forced){
 const gcd=(a,b)=>b?gcd(b,a%b):a, N=(a,b)=>a*a+b*b;
 const mod=(a,p)=>(a%p+p)%p, sqroot=(p)=>{for(let x=1n;x<p;x++)if(mod(x*x+1n,p)===0n)return x;throw Error("not split")};
 let count=0, primeChecks=0, cases=[];
 for(let [kind,rows] of [["weak",weak],["forced",forced]])for(let row of rows)for(let [label,d] of Object.entries(kind==="weak"?{initial:row.initial,best:row.best}:{control:row.control,first:row.first,best:row.best})){
 if(!d)continue;
 const A=d.points.map(z=>z.map(BigInt)), n=A.length, ps=row.blocks.flat().map(BigInt);
 const roots=ps.map(p=>{let t=sqroot(p);return[t,p-t]});let support=[];
 for(let i=0;i<n;i++){
  let s=[];
  for(let j=0;j<row.blocks.length;j++){
   let off=row.blocks.slice(0,j).reduce((a,x)=>a+x.length,0), slots=[];
   for(let k=off;k<off+row.blocks[j].length;k++){
    let [x,y]=A[i],p=ps[k], rr=roots[k];
    // Infer the chosen orientation using the recorded Gaussian factor orientation:
    // g=a+bi with smallest positive a. Find it independently by exact integer search.
    let aa=1n,bb=0n;outer:for(;aa*aa<p;aa++)for(bb=1n;aa*aa+bb*bb<=p;bb++)if(aa*aa+bb*bb===p)break outer;
    let rt=rr.find(t=>mod(aa+bb*t,p)===0n);if(rt===undefined)throw Error("root");
    if(mod(x+y*rt,p)!==0n)slots.push(k);
    primeChecks++;
   }
   if(slots.length!==1)throw Error("type");s.push(slots[0])
  }support.push(s)
 }
 let profiles=new Map(), labels=new Set(), gg=0n, X=0n;
 for(let a of A){let t=N(...a);if(t>X)X=t}
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
 let x=A[i][0]+A[j][0],y=A[i][1]+A[j][1],L=N(x,y);
 if(L===0n)throw Error("overlap");gg=gcd(gg,L);labels.add(L.toString());count++;
 let profile=support[i].map((p,k)=>[p,support[j][k]].sort((a,b)=>a-b).join(":")).join("|");
 let old=profiles.get(profile);if(old!==undefined&&old!==L)throw Error("vector profile label");profiles.set(profile,L)
 }
 let clean=0, targetStats=ps.map(()=>({omit:0,dirty:0})), cleanLabels=new Set();
 for(let [profile,L] of profiles){let union=new Set(profile.split("|").flatMap(x=>x.split(":").map(Number))), good=true;
 for(let k=0;k<ps.length;k++){
  if(!union.has(k)&&L%ps[k]!==0n)throw Error("coverage");
  if(union.has(k)){targetStats[k].omit++;if(L%ps[k]===0n){targetStats[k].dirty++;good=false}}
  primeChecks++;
 }if(good){clean++;cleanLabels.add(L.toString())}}
 if(labels.size!==d.K||profiles.size!==Number(d.V)||gg!==BigInt(d.gcd)||X!==BigInt(d.X)||clean!==Number(d.clean??d.allClean)||cleanLabels.size!==clean)throw Error("receipt mismatch "+kind+label);
 if(kind==="forced"&&label!=="control")for(let p of row.targets){let i=ps.indexOf(BigInt(p)),st=targetStats[i],k=row.blocks[row.blocks.length-1].length;if(st.dirty*(k+1)!==st.omit*(k-1))throw Error("forced fraction")}
 cases.push({kind,label,n,K:labels.size,V:profiles.size,clean,gcd:String(gg),X:String(X)})
 }
 return {count,primeChecks,cases}
};
const fs=require('fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2])),JSON.parse(fs.readFileSync(process.argv[3]))),null,2));
