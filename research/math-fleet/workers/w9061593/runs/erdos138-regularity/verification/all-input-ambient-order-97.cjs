'use strict';

// Exhaustive simultaneous instance for one ambient permutation and every M,t,Q.
function allInputs97() {
  const p=97, num=137, den=10;
  const order=Array.from({length:p},(_,i)=>(i**5)%p);
  if(new Set(order).size!==p) throw Error('Fifth powers did not permute residues');
  // Prove num/den < 3 log(p) using the lower Taylor bound through y^5.
  // The operations below are exact rational operations.
  const add=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]];
  const scale=(x,a)=>[x[0]*a,x[1]];
  const lower=(a,b)=>{
    const x=BigInt(a-b),z=BigInt(a+b);
    let v=[0n,1n];
    for(let j=0;j<=4;j++) {
      const d=BigInt(2*j+1);
      v=add(v,[2n*x**d,d*z**d]);
    }
    return v;
  };
  const bound=scale(add(scale(lower(2,1),6n),lower(97,64)),3n);
  if(BigInt(num)*bound[1]>=BigInt(den)*bound[0]) throw Error('Log cutoff not authenticated');
  const pc=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);
    return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
  const entries=[];
  let tagged=0, tested=0, skippedLengths=0, failing=null;
  const naive={M:1,q:96,t:32,h:32,b:32,raw:'interval of first 32 exterior sites',
    numerator:96*32-32*32,ambientOrder:'0,...,96',exteriorRotation:1,APStart:2,APStep:1};
  const logUpper=add(bound,[189n,4n*3n**11n]);
  if(BigInt(naive.numerator**2)*logUpper[1]<=BigInt(naive.h*naive.q**2)*logUpper[0])
    throw Error('Naive example should fail even the original true logarithmic threshold');
  for(let M=1;M<p;M++) {
    const q=p-M, ext=x=>x===0||x>M;
    tagged+=p*(p-1)*p*q*(q+1);
    const byShape=new Map();
    let any=false;
    for(let h=1;h<=p;h++)for(let b=Math.max(0,h-M);b<=Math.min(h,q);b++) {
      const ts=[];
      for(let t=0;t<=q;t++) {
        const lo=Math.max(0,t+b-q),hi=Math.min(t,b),right=num*h*q*q;
        if(den*(q*lo-t*b)**2>right||den*(q*hi-t*b)**2>right) ts.push(t);
      }
      if(ts.length){byShape.set(h*128+b,ts);any=true}
    }
    if(!any){skippedLengths++;continue}
    const exteriorOrder=order.filter(ext), table=new Uint32Array((q+1)*q*4);
    // One row is the complete circularly rotated t-prefix in four 32-bit limbs.
    for(let shift=0;shift<q;shift++) {
      const words=new Uint32Array(4);
      for(let t=1;t<=q;t++){
        const x=exteriorOrder[t-1], idx=(x===0?q-1:x-M-1);
        const j=(idx+shift)%q;words[j>>>5]|=(1<<(j&31));
        table.set(words,(t*q+shift)*4);
      }
    }
    let effects=0, shapes=0, worst=null;
    // Reverse step p−d gives the same set by taking the other endpoint as start.
    for(let a=0;a<p;a++)for(let d=1;d<=(p-1)/2;d++) {
      const mask=new Uint32Array(4);let b=0,x=a;
      for(let h=1;h<=p;h++,x=(x+d)%p) {
        if(ext(x)){const j=x===0?q-1:x-M-1;mask[j>>>5]|=1<<(j&31);b++}
        const ts=byShape.get(h*128+b);if(!ts)continue;
        shapes++;
        const u=mask[0],v=mask[1],w=mask[2],z=mask[3],limit=num*h*q*q;
        for(const t of ts)for(let shift=0;shift<q;shift++) {
          const off=(t*q+shift)*4;
          const hits=pc(u&table[off])+pc(v&table[off+1])+pc(w&table[off+2])+pc(z&table[off+3]);
          const err=q*hits-t*b;
          if(den*err*err>limit){failing={M,q,a,d,h,b,t,shift,hits};throw Error(JSON.stringify(failing))}
          if(!worst||err*err*worst.h>worst.err**2*h) worst={a,d,h,b,t,shift,hits,err};
          effects++;
        }
      }
    }
    entries.push({M,q,tested:effects,rawAPShapesRequiringIntersections:shapes,worstAmongTested:worst});
    tested+=effects;
  }
  return {p,permutation:'i ↦ i^5 mod 97',cutoff:'137/10 < 3 log(97), by exact rational atanh truncation',
    totalTaggedEventCount:tagged,actualMaskIntersections:tested,uniformlyVacuousLengths:skippedLengths,
    intervalLengths:p-1,entries,naiveCounterexample:naive,finiteVerificationPassed:true};
}
if(typeof module!=='undefined'&&require.main===module) process.stdout.write(JSON.stringify(allInputs97(),null,2)+'\n');
