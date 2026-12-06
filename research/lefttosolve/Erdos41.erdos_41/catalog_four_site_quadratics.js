'use strict';

function quadraticCatalogue(diameter, primeLimit) {
  if (!Number.isInteger(diameter) || diameter<3 || diameter>300 ||
      !Number.isInteger(primeLimit) || primeLimit<2 || primeLimit>1000)
    throw Error('supported range: diameter 3..300 and prime limit 2..1000');
  const choose2=n=>n*(n-1)/2, choose3=n=>n*(n-1)*(n-2)/6;
  const offset3=Array.from({length:diameter+1},(_,k)=>choose3(k-1));
  const offset2=Array.from({length:diameter+1},(_,k)=>choose2(k-1));
  const index=(a,b,c)=>offset3[c]+offset2[b]+a-1;
  const open=new Uint8Array(choose3(diameter));
  const stamps=new Uint32Array(3*diameter+1);
  let stamp=0, remaining=0;
  function isB3(a,b,c) {
    const r=[0,a,b,c]; stamp++;
    for (let i=0;i<4;i++) for (let j=i;j<4;j++) for (let k=j;k<4;k++) {
      const v=r[i]+r[j]+r[k];
      if (stamps[v]===stamp) return false;
      stamps[v]=stamp;
    }
    return true;
  }
  for (let c=3;c<=diameter;c++) for (let b=2;b<c;b++) for (let a=1;a<b;a++) {
    if (isB3(a,b,c)) {open[index(a,b,c)]=1;remaining++;}
  }
  const total=remaining, stages=[];
  let last=[];
  function prime(p) {
    for (let k=2;k*k<=p;k++) if (p%k===0) return false;
    return p>=2;
  }
  for (let p=2;p<=primeLimit && remaining;p++) if (prime(p)) {
    const start=remaining, hits=[];
    const inv=new Int32Array(p);
    for (let i=1;i<p;i++) for (let j=1;j<p;j++) if (i*j%p===1) {inv[i]=j;break;}
    const square=new Uint8Array(p);
    for(let i=0;i<p;i++)square[i*i%p]=1;
    for (let s=0;s<p && remaining;s++) for (let n=1;n<p && remaining;n++) {
      const discr=((s*s-4*n)%p+p)%p;
      if (p===2 ? (s!==1||n!==1) : square[discr]) continue;
      const lines=Array.from({length:p+1},()=>[]);
      const vals=new Int32Array(diameter+1);
      const checkedPowers=new Map([[0,[1,0]]]);
      function times(v,w) {
        const product=v[1]*w[1];
        return [((v[0]*w[0]-product*n)%p+p)%p,(v[0]*w[1]+v[1]*w[0]+product*s)%p];
      }
      function power(k) {
        if (!checkedPowers.has(k)) {
          const half=power(Math.floor(k/2)), squared=times(half,half);
          checkedPowers.set(k,k%2 ? times(squared,[0,1]) : squared);
        }
        return checkedPowers.get(k);
      }
      function verifyWitness(a,b,c) {
        const A=power(a),B=power(b),C=power(c);
        const det=(v,w)=>((v[0]-1)*w[1]-(w[0]-1)*v[1])%p;
        if(det(A,B)||det(A,C)||new Set([[1,0],A,B,C].map(String)).size!==4)
          throw Error('independent power and determinant check failed');
      }
      let A=1,B=0;
      for (let j=1;j<=diameter;j++) {
        const nextA=(p-n)*B%p;
        B=(A+s*B)%p; A=nextA;
        vals[j]=A+p*B;
        if(A===1&&B===0)continue;
        const delta=(A+p-1)%p, direction=delta ? B*inv[delta]%p : p;
        const row=lines[direction];
        for(let i=0;i<row.length;i++) {
          const a=row[i];
          if(vals[a]===vals[j])continue;
          for(let t=i+1;t<row.length;t++) {
            const b=row[t], at=index(a,b,j);
            if(!open[at]||vals[a]===vals[b]||vals[b]===vals[j])continue;
            verifyWitness(a,b,j);
            open[at]=0;remaining--;
            if(start<=30) hits.push([a,b,j,p,s,n]);
          }
        }
        row.push(j);
      }
    }
    stages.push([p,start-remaining,remaining]);
    if (start!==remaining)last=hits;
  }
  const missed=[];
  if(remaining)for(let c=3;c<=diameter;c++)for(let b=2;b<c;b++)for(let a=1;a<b;a++)
    if(open[index(a,b,c)])missed.push([a,b,c]);
  return {diameter,prime_limit:primeLimit,normalized_B3_rows:total,uncovered:remaining,
    stages, witnesses_at_last_prime:last,first_uncovered:missed.slice(0,20)};
}
if(typeof require!=='undefined' && require.main===module) {
  console.log(JSON.stringify(quadraticCatalogue(Number(process.argv[2]||216),
    Number(process.argv[3]||311)),null,2));
}
