'use strict';

function verifyCenteredSaturation(){
  const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
  function choose(n,j){
    if(j<0||j>n)return 0;
    let c=1;for(let i=1;i<=j;i++)c=c*(n-i+1)/i;
    return c;
  }
  function capacities(h,dim,full=false) {
    const totals=Array(h).fill(0);
    for(let k=1;k<=h;k++) {
      function walk(i,p,q,g) {
        if(i===dim) {
          const counts=Array(k).fill(0);
          for(let r=k+q-h;r<=h-p;r++)if(gcd(g,Math.abs(r))===1)counts[(r%k+k)%k]++;
          for(let s=0;s<h;s++)for(const a of counts)totals[s]+=Math.min(2*s+1,a);
          return;
        }
        for(let c=-(h-k-q);c<=h-p;c++) {
          if(c===0&&full)continue;
          walk(i+1,p+Math.max(c,0),q+Math.max(-c,0),gcd(g,Math.abs(c)));
        }
      }
      walk(0,0,0,k);
    }
    return totals;
  }
  function bh(row,h){
    const seen=new Set();
    function walk(i,k,sum){
      if(k===0){if(seen.has(sum))return false;seen.add(sum);return true}
      for(let j=i;j<row.length;j++)if(!walk(j,k-1,sum+row[j]))return false;
      return true;
    }
    return walk(0,h,0n);
  }
  const orders=[];
  for(let h=1;h<=6;h++){
    const coeffs=[];
    for(let d=0;d<=2*h-1;d++)coeffs.push(capacities(h,d,true));
    const cases=[];
    for(let m=2;m<=(h===6?6:7);m++) {
      let d=1;for(let i=1;i<=h;i++)d=d*i/gcd(d,i);
      const D=BigInt(d),B=BigInt(8*d*h+3),T=D*B**BigInt(m+2),M=2n*T;
      const row=[0n,...Array.from({length:m-2},(_,i)=>T+D*B**BigInt(i)),M];
      if(!bh(row,h))throw Error('h-sum collision');
      const seen=new Set(),actual=Array(h).fill(0);
      function walk(i,p,q,g,n) {
        if(i===m) {
          if(p<=q||g!==1)return;
          const k=BigInt(p-q);
          if(n%k!==0n)throw Error('nonintegral form');
          const x=n/k;
          if(seen.has(x))throw Error('duplicate');
          seen.add(x);
          for(let s=0;s<h;s++)if(-BigInt(s)*M<=x&&x<=BigInt(s+1)*M)actual[s]++;
          return;
        }
        for(let c=-(h-1-q);c<=h-p;c++)walk(i+1,p+Math.max(0,c),q+Math.max(0,-c),gcd(g,Math.abs(c)),n+BigInt(c)*row[i]);
      }
      walk(0,0,0,0,0n);
      const cap=capacities(h,m-2).map(x=>x+1);
      const poly=cap.map((_,s)=>1+coeffs.reduce((v,b,j)=>v+b[s]*choose(m-2,j),0));
      if(actual.some((a,s)=>a!==cap[s]||a!==poly[s]))throw Error('simultaneous attainment');
      if(actual.at(-1)!==seen.size)throw Error('outermost interval');
      for(let s=1;s+1<h;s++)if(actual[s+1]-actual[s]>actual[s]-actual[s-1])throw Error('discrete concavity');
      cases.push({m,actual});
    }
    orders.push({h,coeffsBySupport:coeffs,cases});
  }
  return {status:'PASS',orders};
}

if(require.main===module) console.log(JSON.stringify(verifyCenteredSaturation(),null,2));
module.exports={verifyCenteredSaturation};
