'use strict';

function factorial(n) {
  let p = 1n;
  for (let i = 2; i <= n; i++) p *= BigInt(i);
  return p;
}

function central(m) {
  return factorial(2*m)/(factorial(m)**2n);
}

function permanent(a) {
  let dp = [1n];
  for (const row of a) {
    const next = [];
    for (const mask of Object.keys(dp).map(Number)) {
      for (let i = 0; i < a.length; i++) {
        if (mask & 1 << i) continue;
        const k = mask | 1 << i;
        next[k] = (next[k] || 0n) + dp[mask]*row[i];
      }
    }
    dp = next;
  }
  return dp[(1<<a.length)-1];
}

function countWeights(positive, total) {
  let dp = [1n];
  for (const p of positive) {
    const next = Array(dp.length+1).fill(0n);
    dp.forEach((c,i) => { next[i] += (total-p)*c; next[i+1] += p*c; });
    dp = next;
  }
  return dp;
}

function verify() {
  let seed=35791;
  function random(k) {
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    return seed%k;
  }
  let matrices=0, cuts=0, supportLines=0, strictImprovements=0, integralChecks=0, orphanChecks=0;
  for (let n=2; n<=10; n++) {
    const m=Math.floor(n/2), N=BigInt(n), den=central(m);
    const fn=Array.from({length:m+1},(_,j)=>4n**BigInt(j)*central(m-j));
    for (let rep=0; rep<22; rep++) {
      const a=Array.from({length:n},()=>Array(n).fill(0n));
      const count=rep===0?1:1+random(7);
      for(let z=0;z<count;z++) {
        const p=Array.from({length:n},(_,i)=>i);
        if (rep!==0) for(let i=n-1;i>0;i--) {
          const j=random(i+1);
          [p[i],p[j]]=[p[j],p[i]];
        }
        p.forEach((j,i)=>{a[i][j]++;a[n-1-i][n-1-j]++;});
      }
      const h=2n*BigInt(count), left=permanent(a)*N**N, right=h**N*factorial(n);
      matrices++;
      for(let mask=0;mask<1<<m;mask++) {
        let ss=0n, mx=0n;
        for(let i=0;i<m;i++) {
          let ab=0n;
          for(let j=0;j<m;j++) ab+=(mask & 1<<j?1n:-1n)*(a[i][j]-a[i][n-1-j]);
          ss+=ab*ab;
          if(ab*ab>mx) mx=ab*ab;
        }
        if(n%2) ss-=mx;
        for(let j=0;j<m;j++) {
          const f=fn[j], l=BigInt(2*m-2*j-1), q=den*l;
          const numer=f*(l-BigInt(j))*(q+f)*h*h + f*ss*q, denom=q*(q+f)*h*h;
          if(left*denom<right*numer) throw Error('permanent lower bound at n='+n);
          if(j && numer*(2n*BigInt(m))*h*h>denom*(2n*BigInt(m)*h*h+ss)) strictImprovements++;
          supportLines++;
        }
        cuts++;
      }
    }
    // Independent Bernoulli row convolution versus the exact zero/one corner expansion.
    for(let z=0;z<120;z++) {
      const h=4n, v=Array.from({length:m},()=>BigInt(random(9)-4));
      const balanced=countWeights(v.flatMap(b=>[h+b,h-b]),2n*h)[m];
      const corner=countWeights(v.map(b=>b*b),h*h);
      const sum=corner.reduce((s,c,j)=>s+c*fn[j],0n);
      if(sum!==balanced) throw Error('Fourier coefficient mismatch');
      const t=v.reduce((s,b)=>s+b*b,0n), j=Number(t/(h*h)), u=t%(h*h);
      const interpolated=fn[j]*(h*h-u)+(fn[Math.min(m,j+1)])*u;
      if(sum<h**BigInt(2*(m-1))*interpolated) throw Error('lower envelope');
      integralChecks++;
      const rem=v.slice(1).flatMap(b=>[h+b,h-b]);
      for(let orphan=-4n;orphan<=4n;orphan++) {
        const c=countWeights([...rem,h,h+orphan],2n*h)[m];
        if(c!==countWeights([...rem,h,h],2n*h)[m]) throw Error('orphan cancellation');
        orphanChecks++;
      }
    }
  }
  if(!strictImprovements) throw Error('higher support line never active');
  return {matrices,cuts,supportLines,strictImprovements,integralChecks,orphanChecks,arithmetic:'exact integers',wholeProblemChecked:false};
}

module.exports = {verify};
if (require.main===module) console.log(JSON.stringify(verify(),null,2));
