"use strict";
function units(ps){const P=ps.reduce((s,p)=>s*p,1),u=new Uint8Array(P);u.fill(1);for(const p of ps)for(let j=0;j<P;j+=p)u[j]=0;return u;}
function run(ps,y,H){
  const old=ps.filter(p=>p<=y),fresh=ps.filter(p=>p>y),small=units(old),large=units(ps),P=large.length;
  const out=new Array(P),hist=new Map(),hiddenBound=new Int32Array(P),changedCount=new Int32Array(P);
  const emptyTotal=fresh.map(()=>0),chosenEmpty=fresh.map(()=>0);
  for(let t=0;t<P;t++){
    let word=0n;
    const missing=fresh.map(p=>new Uint8Array(p).fill(1));
    for(let i=0;i<H;i++){
      if(small[(i+t)%small.length])for(let j=0;j<fresh.length;j++)missing[j][i%fresh[j]]=0;
      if(large[(i+t)%P])word|=1n<<BigInt(i);
    }
    let lower=1,nInvisible=0;
    for(let j=0;j<fresh.length;j++){
      const p=fresh[j],U=missing[j].reduce((a,b)=>a+b);
      emptyTotal[j]+=U;
      const actual=(p-t%p)%p;
      if(missing[j][actual]){chosenEmpty[j]++;lower*=U;if(U>=2)nInvisible++;}
    }
    out[t]=word;hist.set(word,(hist.get(word)||0)+1);hiddenBound[t]=lower;changedCount[t]=nInvisible;
  }
  let ambiguous=0,forcedAmbiguous=0,largestForced=0,maxConcurrent=0;
  for(let t=0;t<P;t++){
    if(hiddenBound[t]>hist.get(out[t]))throw Error("changed hidden CRT rows exceeded actual fiber");
    ambiguous+=Number(hist.get(out[t])>1);forcedAmbiguous+=Number(hiddenBound[t]>1);
    largestForced=Math.max(largestForced,hiddenBound[t]);maxConcurrent=Math.max(maxConcurrent,changedCount[t]);
  }
  for(let j=0;j<fresh.length;j++)if(chosenEmpty[j]*fresh[j]!==emptyTotal[j])throw Error("conditional mean hidden count");
  return {X:ps.at(-1),y,H,period:P,ambiguous,forcedAmbiguous,largestForced,maxConcurrent,emptyTotal,chosenEmpty};
}
const tests=[];
for(const ps of [[2,3,5,7],[2,3,5,7,11],[2,3,5,7,11,13]])for(const y of [3,5])for(const H of [8,15,24,40,60,90])tests.push(run(ps,y,H));
console.log(JSON.stringify({phaseExperiments:tests.reduce((s,x)=>s+x.period,0),tests},null,2));
