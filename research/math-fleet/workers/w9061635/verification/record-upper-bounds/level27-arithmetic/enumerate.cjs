function scanWilson(degree, high, firstState=0, stateCount=128, bits=7, pilotLimit=Infinity) {
  const U=BigInt(high),B=U*(U+1n), primes=[];
  for(let n=2;primes.length<degree;n++){let yes=true;for(const p of primes){if(p*p>n)break;if(n%p===0){yes=false;break;}}if(yes)primes.push(n);}
  const small=primes.slice(0,degree-1).reduce((a,p)=>a*BigInt(p),1n), max=Number(B/small);
  for(let n=primes.at(-1)+1;n<=max;n++){let ok=true;for(const p of primes){if(p*p>n)break;if(n%p===0){ok=false;break;}}if(ok)primes.push(n);}
  const ps=primes.filter(p=>p<=max),bs=ps.map(BigInt),mins=ps.map((p,i)=>{let a=[1n];for(let k=1;k<=degree&&i+k<=ps.length;k++)a.push(a[k-1]*bs[i+k-1]);return a});
  const mods=[157,163,167,173,179,181], prod=mods.reduce((a,b)=>a*b,1),mask=mods.map(q=>{const m=new Uint8Array(q);for(let i=0;i<q;i++)m[i*i%q]=1;return m;});
  const modProd=BigInt(prod);
  if(!Number.isSafeInteger(prod))throw Error("inexact modular base");
  let supports=0,multiples=0,survivors=0,testedExact=0,maxQ=0,solutions=[],complete=true;
  const pilotStop=Symbol('pilot');
  function isqrt(x){if(x<2n)return x;let v=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){const n=(v+x/v)>>1n;if(n>=v)return v;v=n;}}
  function visit(i,k,a,cap){
    if(k===1){
      const res=Number(a%modProd);
      const r0=res%157,r1=res%163,r2=res%167,r3=res%173,r4=res%179,r5=res%181;
      for(let j=i;j<ps.length&&bs[j]<=cap;j++){
        let last=Number(cap/bs[j]),p=ps[j];supports++;multiples+=last;if(last>maxQ)maxQ=last;
        if(multiples>pilotLimit)throw pilotStop;
        for(let q=1;q<=last;q++){
          const t=4*p*q;
          if(!mask[0][(r0*t+1)%157]||!mask[1][(r1*t+1)%163]||!mask[2][(r2*t+1)%167]||
             !mask[3][(r3*t+1)%173]||!mask[4][(r4*t+1)%179]||!mask[5][(r5*t+1)%181])continue;
          survivors++;
          const d=BigInt(t)*a+1n;
          if((d%16n)>9n)continue;
          testedExact++;
          const sq=isqrt(d);
          if(sq*sq===d)solutions.push({m:String((sq-1n)/2n),product:String(a*bs[j]),multiple:q,discriminant:String(d)});
        }
      }
      return;
    }
    for(let j=i;j<=ps.length-k;j++){
      if(mins[j][k]>cap)break;
      visit(j+1,k-1,a*bs[j],cap/bs[j]);
    }
  }
  const maskLimit=Math.min(2**bits,firstState+stateCount);
  try{for(let s=firstState;s<maskLimit;s++){
    let a=1n,k=degree;
    for(let j=0;j<bits;j++)if(s&(1<<j)){a*=bs[j];k--;}
    if(mins[bits][k]!==undefined&&mins[bits][k]*a<=B)visit(bits,k,a,B/a);
  }
  }catch(e){if(e!==pilotStop)throw e;complete=false;}
  return {complete,degree,upper:String(U),cap:String(B),firstState,stateCount:maskLimit-firstState,lowerPrimeCount:bits,selectedMaskMeaning:"bit j includes the j-th prime, with p0=2",primeBound:max,supports,multiples,maxQ,passesSixResidueTables:survivors,exactSquareTests:testedExact,perfectSquares:solutions};
}

if (require.main === module) {
  const fs = require("node:fs");
  const tasks = JSON.parse(fs.readFileSync(process.argv[2], "utf8"))[Number(process.argv[3])];
  const start=Number(process.argv[4] || 0), stop=Number(process.argv[5] || tasks.length);
  for (let i=start;i<stop;i++) {
    const {bits,mask}=tasks[i];
    console.log(JSON.stringify({i,...scanWilson(27,"1891859025782808017649",mask,1,bits)}));
  }
}
module.exports = {scanWilson};
