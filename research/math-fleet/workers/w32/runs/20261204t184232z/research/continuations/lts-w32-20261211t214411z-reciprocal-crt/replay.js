function replay(previous) {
 const prod=xs=>xs.reduce((a,b)=>a*b,1n);
 const ptest=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
 const fact=n=>{let a=[];for(let p=2;p*p<=n;p++){while(n%p===0){a.push(p);n/=p}}if(n>1)a.push(n);return a};
 function differences(blocks){
  const ms=blocks.map(b=>prod(b.map(BigInt))),Q=prod(ms),w=ms.map(m=>Q/m),D=new Set(),S=new Set();let vectors=0,primeChecks=0;
  function rec(i,x,y,s,word){
   if(i===w.length){
    if(s===0)return;
    const d=x*x+y*y;if(d===0n)throw Error("zero cross difference");
    D.add(d);vectors++;
    const signature=word.map(t=>t===0?"0":"1").join("");S.add(signature);
    for(let j=0;j<blocks.length;j++)for(const p of blocks[j]){
      if((d%BigInt(p)===0n)!==(word[j]===0))throw Error("prime support");
      if(word[j]===0&&d%(BigInt(p)**2n)!==0n)throw Error("prime-square support");
      primeChecks++;
    }
    return;
   }
   for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++)rec(i+1,x+BigInt(a)*w[i],y+BigInt(b)*w[i],s^((a*a+b*b)%2),[...word,a*a+b*b]);
  }
  rec(0,0n,0n,0,[]);
  return {K:D.size,support:S.size,vectors,primeChecks};
 }
 function cartesian(blocks,mask="parity"){
  const ms=blocks.map(b=>prod(b.map(BigInt))),Q=prod(ms),ws=ms.map(m=>Q/m);
  let A=[],B=[];
  function rec(j,x,y,h,first){
   if(j===ms.length){if(mask==="parity")(h%2?B:A).push([x,y]);else if(h===ms.length/2)(first?B:A).push([x,y]);return}
   for(let a=0;a<2;a++)for(let b=0;b<2;b++)rec(j+1,x+BigInt(a)*ws[j],y+BigInt(b)*ws[j],h+(a^b),j===0?(a^b):first);
  }
  rec(0,0n,0n,0,0);
  if(A.length!==B.length||!A.length)throw Error("balance");
  const D=new Set();let pinMin=A.length,pinMax=0,checks=0;
  for(const [x,y] of A){const P=new Set();for(const [u,v] of B){const d=(x-u)*(x-u)+(y-v)*(y-v);if(!d)throw Error("disjoint");D.add(d);P.add(d);checks++}pinMin=Math.min(pinMin,P.size);pinMax=Math.max(pinMax,P.size)}
  return {n:A.length,K:D.size,pinMin,pinMax,checks,mask};
 }
 let cases=[],census=[],vectors=0,primeChecks=0;
 for(const old of previous.results){const now=differences(old.blocks);if(now.K!==old.K||now.support!==old.support)throw Error("replay");cases.push({blocks:old.blocks,...now});vectors+=now.vectors;primeChecks+=now.primeChecks}
 const ps=[];for(let p=5;ps.length<12;p++)if(p%4===1&&ptest(p))ps.push(p);
 for(let i=0;i<ps.length;i++)for(let j=i+1;j<ps.length;j++)for(let k=j+1;k<ps.length;k++){
  const now=differences([[ps[i]],[ps[j]],[ps[k]]]),ap=ps[i]+ps[k]===2*ps[j];if(now.K!==(ap?48:49))throw Error("AP criterion");
  if(ap)census.push([ps[i],ps[j],ps[k]]);vectors+=now.vectors;primeChecks+=now.primeChecks;
 }
 if(census.length!==previous.census.length)throw Error("census mismatch");
 const polynomial=t=>[(t-4)**2+9,t*t+25,(t+4)**2+9];
 function scan(min,cut){for(let t=Math.ceil(min/6)*6;t<200000;t+=6){
  if(t%5!==1&&t%5!==4)continue;
  const ms=polynomial(t),blocks=ms.map(fact);
  if(blocks.some(b=>b.some(p=>p<=cut||p%4!==1)||new Set(b).size!==b.length)||new Set(blocks.flat()).size!==blocks.flat().length)continue;
  if(ms[0]+ms[2]!==2*ms[1])throw Error("AP");
  return {t,ms,blocks};
 }throw Error("scan exhausted")}
 const seeds=[scan(6,5),scan(24,5),scan(100,5),scan(1000,109)];
 let apCases=[];
 for(const s of seeds){const d=differences(s.blocks),c=cartesian(s.blocks);if(d.K!==48||c.K!==48)throw Error("composite AP");apCases.push({...s,...d,...c});vectors+=d.vectors;primeChecks+=d.primeChecks;}
 const multi=[...seeds[0].blocks,...seeds[3].blocks];
 if(new Set(multi.flat()).size!==multi.flat().length)throw Error("not distinct");
 const d=differences(multi),c=cartesian(multi);if(c.K!==d.K||d.K>33304)throw Error("transport");
 vectors+=d.vectors;primeChecks+=d.primeChecks;
 let masks=[];
 for(const blocks of [previous.results[3].blocks,previous.results[7].blocks, multi])masks.push({blocks,...cartesian(blocks,"weight")});
 return {cases,census,vectors,primeChecks,apCases,multi:{blocks:multi,...d,...c},masks};
}
console.log(JSON.stringify(replay(JSON.parse(require('fs').readFileSync(process.argv[2]||'reciprocal-crt-results.json','utf8'))),null,2));
