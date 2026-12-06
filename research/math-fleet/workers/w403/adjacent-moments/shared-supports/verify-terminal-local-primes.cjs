#!/usr/bin/env node
"use strict";

function checkPrimeCases(){
  function prime(n){for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>1}
  function ord(n,l){if(n===0n)throw Error('unexpected zero coefficient');n=n<0n?-n:n;let v=0;for(let d=BigInt(l);n%d===0n;n/=d)v++;return v;}
  function factorialVal(k,l){let v=0;for(let q=k;q>=l;){q=Math.floor(q/l);v+=q}return v;}
  // If A is a polynomial with A(0)=1 and S^b=A, return b^k k! [z^k] S.
  // Differentiating gives b A S'=A'S and the division-free recurrence below.
  function scaledCoefficient(roots,b,k){
    const B=BigInt(b),a=Array(k+1).fill(0n);a[0]=1n;
    roots.forEach((r,i)=>{for(let j=Math.min(k,i+1);j>0;j--)a[j]+=BigInt(r)*a[j-1];});
    const d=[1n];
    for(let n=1;n<=k;n++){
      let num=0n,co=1n;
      for(let i=1;i<=n;i++){num+=((B+1n)*BigInt(i)-B*BigInt(n))*a[i]*co*d[n-i];co*=B*BigInt(n-i);}
      d.push(num)
    }
    return d[k];
  }
  function check(g,b,l,p){
    const k=g/b,m=k/(l-1),B=BigInt(b);
    const num=scaledCoefficient(Array.from({length:g},(_,i)=>p+i+1),b,k);
    const observed=ord(num,l)-k*ord(B,l)-factorialVal(k,l);
    const expected=-m-factorialVal(m,l);
    if(observed!==expected)throw Error(JSON.stringify({g,b,l,p,observed,expected}));
  }
  const primes=[2,3,5,7,11,13,17,19],byPrime={},rows=[];
  for(const l of primes){
    if(!prime(l))throw Error('nonprime');
    let count=0;
    for(let m=1;m<=7;m++)for(let co=1;co<=4;co++){
      const b=l*co,k=(l-1)*m,g=b*k;
      if(g%2||g%(l*l)===0||g>10000)continue;
      const points=[-g,-g-1,-2,-1,0,1,2,11,29,1301];
      for(const p of points){check(g,b,l,p);count++}
      rows.push([l,b,k,g]);
    }
    byPrime[l]=count;
  }
  let centeredOddRoots=0;
  for(let b=2;b<=20;b++)for(let k=1;k<=19;k+=2){
    const g=b*k;if(g%2)continue;
    const roots=Array.from({length:g},(_,i)=>2*(i+1)-g-1);
    if(scaledCoefficient(roots,b,k)!==0n)throw Error('central factor');
    centeredOddRoots++;
  }
  let quadraticCases=0;
  for(let b=2;b<=120;b++)for(const p of [-11,-1,0,1,2,57,1007]){
    const g=b*2,x=BigInt(2*p+g+1),B=BigInt(b),G=BigInt(g);
    const num=scaledCoefficient(Array.from({length:g},(_,i)=>p+i+1),b,2);
    if(12n*num!==2n*B*B*(3n*x*x-G*G+1n))throw Error('quadratic form');
    quadraticCases++;
  }
  const residualRows=[]; let nonconstantRootFree=0;
  for(const l of [3,5,7,11,13,17,19]){
    for(let k=l-1;k<=4*(l-1);k++){
      const b=l,g=b*k,q=l-1,r=k%q;
      if(!r||g%2||g%(l*l)===0)continue;
      const m=Math.floor(k/q),scale=m+factorialVal(m,l),roots=Array.from({length:g},(_,i)=>i+1);
      const residue=Array(r+1).fill(0);
      for(let j=0;j<=k;j++){
        const num=scaledCoefficient(roots,b,j);if(num===0n)continue;
        const vn=ord(num,l),vd=j+factorialVal(j,l),net=scale+vn-vd;
        if(net<0||(!net&&k-j>r))throw Error('coefficient inequality');
        if(net)continue;
        const L=BigInt(l);let den=(BigInt(b)**BigInt(j));for(let h=1;h<=j;h++)den*=BigInt(h);
        const top=((num/L**BigInt(vn))%L+L)%L,bot=(den/L**BigInt(vd))%L;
        residue[k-j]=Number(top*bot**BigInt(l-2)%L);
      }
      if(residue[r]===0)throw Error('wrong degree');
      const zeroClasses=[];
      for(let p=0;p<l;p++){let value=0;for(let i=r;i>=0;i--)value=(value*p+residue[i])%l;if(!value)zeroClasses.push(p)}
      if(zeroClasses.length>r)throw Error('too many roots');
      if(!zeroClasses.length)nonconstantRootFree++;
      residualRows.push({l,k,r,zeroClasses});
    }
  }
  const examples=residualRows.filter(row=>row.l===5).slice(0,4);
  const repeatedPrimeCases={}; let oddDivisorChecks=0;
  for(const l of primes){
    let count=0;
    for(let a=2;a<=5;a++)for(let factor=1;factor<=3;factor++)for(let m=1;m<=4;m++){
      const b=l**a*factor,k=(l-1)*m,g=b*k;
      if(k%l===0||g%2||g>16000)continue;
      for(const p of [-g,-1,0,1,101]){check(g,b,l,p);count++;}
    }
    repeatedPrimeCases[l]=count;
  }
  for(const l of [3,5,7,11,13,17,19]){
    for(let b=2;b<=16;b++)for(let multiple=1;multiple<=5;multiple++){
      const k=l*multiple,g=b*k;if(g%2)continue;
      for(const p of [-g,-1,0,1,10]){
        const num=scaledCoefficient(Array.from({length:g},(_,i)=>p+i+1),b,k);
        if(num!==0n && ord(num,l)<=k*ord(BigInt(b),l)+factorialVal(k,l))throw Error('odd divisor failure');
        oddDivisorChecks++;
      }
    }
  }
  return {repeatedPrimeCases,oddDivisorChecks,residuePolynomials:residualRows.length,nonconstantRootFree,examples,centeredOddRoots,quadraticCases,primes,byPrime,parameterRows:rows.length,checks:Object.values(byPrime).reduce((a,b)=>a+b,0),maximumGap:Math.max(...rows.map(r=>r[3])),includesCompositeRoots:rows.some(r=>!prime(r[1])),signedIntegerArguments:true}
}

console.log(JSON.stringify(checkPrimeCases(), null, 2));
