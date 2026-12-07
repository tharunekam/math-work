"use strict";
// k is the progression coordinate. Only the final discriminant is a large integer.
function scan(n, jLo, jHi, limit, keepGoing = true) {
  if (![n,jLo,jHi,limit].every(Number.isSafeInteger) || n<0 || n>1e8 || jLo<1 || jHi>100000 || jHi<jLo || limit<1 || limit>1e12) throw Error("invalid bounds");
  const mod=(x,m)=>((x%m)+m)%m;
  const primes=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79];
  const squares=primes.map(p=>{const s=new Uint8Array(p);for(let i=0;i<p;i++)s[i*i%p]=1;return s;});
  function root(x) {
    if(x<2n) return x;
    let y=1n<<BigInt((x.toString(2).length+1)>>1);
    for(;;){let z=(y+x/y)>>1n;if(z>=y)return y;y=z;}
  }
  // Lift all roots of z^3-z = 24*n (mod size) once, then test 24 lifts per root.
  const spf=new Int32Array(jHi+1);
  for(let p=2;p<=jHi;p++)if(!spf[p])for(let m=p;m<=jHi;m+=p)if(!spf[m])spf[m]=p;
  const rootTable=[[],[0]], n24=24*n;
  function inverse(a,p){let x=a,y=p,u=1,v=0;while(y){const t=Math.floor(x/y);[x,y]=[y,x-t*y];[u,v]=[v,u-t*v];}return mod(u,p);}
  for(let m=2;m<=jHi;m++){
    const p=spf[m],d=m/p, roots=[];
    if(d===1||d%p===0){
      for(const a of rootTable[d])for(let z=a;z<m;z+=d)if(mod((z*z%m)*z-z-n24,m)===0)roots.push(z);
    }else{
      const inv=inverse(d%p,p);
      for(const a of rootTable[d])for(const b of rootTable[p])roots.push(a+d*mod((b-a)*inv,p));
    }
    rootTable[m]=roots;
  }
  // At p not dividing 6j, the numerator times 6j is a square modulo p iff
  // the quotient is a square. Cache this predicate in the pair (j mod p,z mod p).
  const byPrime=primes.map((p,i)=>Array.from({length:p},(_,j)=>{
    const row=new Uint8Array(p);
    for(let z=0;z<p;z++)row[z]=j===0?1:squares[i][mod((n24%p-2*j*(j*j-1)-z*z*z+z)*6*j,p)];
    return row;
  }));
  const N=24n*BigInt(n), found=[], seen=new Set(), counts={signedJ:0,localJ:0,progressions:0,squareTests:0};
  for(let size=jLo;size<=jHi;size++) for(const sign of [1,-1]){
    const j=sign*size, J=BigInt(j), base=N-2n*J*(J*J-1n), den=6n*J, step=24*size, S=BigInt(step);
    const qNumer=z=>base-z*z*z+z;
    const q=z=>qNumer(z)/den;
    counts.signedJ++;
    // Odd z; Q is an integer square of parity opposite to j exactly when
    // its numerator is congruent to zero or 6*j, as appropriate, modulo 24*abs(j).
    const want=mod(Number((base-den*BigInt(size%2===0?1:0))%S),step);
    const roots=[];
    // Cubes are evaluated modulo step using modular multiplication; operands remain below 2^53.
    for(const a of rootTable[size])for(let z=a;z<step;z+=size)if(z%2 && mod((z*z%step)*z-z,step)===want)roots.push(z);
    if(!roots.length)continue;
    let lo=-limit, hi=limit;
    if(sign>0){
      if(qNumer(BigInt(lo))<0n)continue;
      let a=lo,b=hi;while(a<b){let m=Math.ceil((a+b)/2);if(qNumer(BigInt(m))>=0n)a=m;else b=m-1;}hi=a;
    }else{
      if(qNumer(BigInt(hi))>0n)continue;
      let a=lo,b=hi;while(a<b){let m=Math.floor((a+b)/2);if(qNumer(BigInt(m))<=0n)b=m;else a=m+1;}lo=a;
    }
    counts.localJ++;
    const zMasks=byPrime.map((table,i)=>table[mod(j,primes[i])]);
    for(const z0 of roots){
      const kMin=Math.ceil((lo-z0)/step),kMax=Math.floor((hi-z0)/step);
      if(kMax<kMin)continue;
      counts.progressions++;
      const wheelCount=(kMax-kMin<200?0:kMax-kMin<20000?2:4);
      const masks=primes.slice(0,wheelCount).map((p,i)=>Array.from({length:p},(_,k)=>zMasks[i][(z0%p+(step%p)*k)%p]));
      let period=1, residues=[0];
      for(let i=0;i<wheelCount;i++){
        const p=primes[i], next=[];
        for(let t=0;t<p;t++)for(const r of residues){const v=r+t*period;if(masks[i][v%p])next.push(v);}
        period*=p;residues=next;
      }
      for(const r of residues){
        const start=kMin+mod(r-kMin,period);
        candidate:for(let k=start;k<=kMax;k+=period){
          const zNumber=z0+k*step;
          for(let i=wheelCount;i<primes.length;i++)if(!zMasks[i][mod(zNumber,primes[i])])continue candidate;
          counts.squareTests++;
          const z=BigInt(zNumber),d=q(z),t=root(d);
          if(t*t!==d)continue;
          const a=(J+t-1n)/2n,b=(J-t-1n)/2n,c=(z-1n)/2n;
          const P=x=>x*(x+1n)*(2n*x+1n)/6n;
          if(P(a)+P(b)+P(c)!==BigInt(n))throw Error("bad reconstructed triple");
          const tuple=[a,b,c].sort((x,y)=>x<y?-1:x>y?1:0).map(String);
          if(!seen.has(tuple.join(","))){seen.add(tuple.join(","));found.push(tuple);if(!keepGoing)return {n,jLo,jHi,limit,counts,found};}
        }
      }
    }
  }
  return {n,jLo,jHi,limit,counts,found};
}

function smoke(){
  let compared=0;
  const P=x=>x*(x+1)*(2*x+1)/6;
  for(let n=0;n<=100;n++){
    const want=new Set();
    // Certified bounds: abs(j)<=10 and abs(z)<=23 give
    // abs(r)^2 <= (24*100+23^3+23+2*10*(10^2+1))/6 < 2800,
    // hence abs(a), abs(b) < 33.
    for(let a=-33;a<=33;a++)for(let b=-33;b<=33;b++)for(let c=-12;c<=12;c++){
      const j=Math.abs(a+b+1);
      if(j>=1 && j<=10 && Math.abs(2*c+1)<=23 && P(a)+P(b)+P(c)===n)
        want.add([a,b,c].sort((x,y)=>x-y).join(","));
    }
    const got=scan(n,1,10,23).found.map(t=>t.join(","));
    if(got.length!==want.size || got.some(t=>!want.has(t)))throw Error("direct comparison at n="+n);
    compared+=got.length;
  }
  return {rightHandSides:101,compared};
}
const args=process.argv.slice(2);
if(args[0]==="--receipt"){
  console.log(JSON.stringify({smoke:smoke(),runs:[scan(8782,1,20000,10000000),scan(8782,1,64,1000000000)]},null,2));
}else{
  if(args.length!==4)throw Error("node discriminant.mjs n jLo jHi maxAbsZ | --receipt");
  console.log(JSON.stringify(scan(...args.map(Number)),null,2));
}
