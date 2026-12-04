function run() {
  function b3(A) {
    const sums = new Set();
    for (let i=0;i<A.length;i++) for (let j=i;j<A.length;j++) for (let k=j;k<A.length;k++) {
      const v=A[i]+A[j]+A[k]; if (sums.has(v)) return false; sums.add(v);
    }
    return true;
  }
  const sets=[];
  for (let mask=0;mask<8192;mask++) {
    const A=Array.from({length:13},(_,i)=>i).filter(i=>(mask>>i)&1);
    if (b3(A)) sets.push(A);
  }
  const small=sets.length;
  let seed=20261204;
  function next() {seed=(Math.imul(seed,1664525)+1013904223)>>>0; return seed;}
  for (let j=0;j<12;j++) {
    const A=[0]; const N=200+70*j;
    for (let k=0;k<5000 && A.length<8+(j%3);k++) {
      const a=next()%(N+1);
      if (!A.includes(a) && b3([...A,a])) A.push(a);
    }
    A.sort((a,b)=>a-b); sets.push(A);
  }
  sets.push([1,4,16,64,256,1024,4096,16384]);
  const inc=(M,k,w=1)=>M.set(k,(M.get(k)||0)+w);
  const check=(p,c)=>{if(!p) throw new Error(c);};
  let shifts=0, blocks=0, pairChecks=0, properShifts=0, maxProper=0, maxM=0;
  for (const A of sets) {
    const m=A.length, B=A.length?A[m-1]-A[0]:0; maxM=Math.max(maxM,m);
    const H2=new Map(), H3=new Map(), H4=new Map(), R4=new Map(), S=new Set(), D=new Set(), F=new Map();
    for (const a of A) for (const b of A) {
      inc(H2,a+b); D.add(a-b);
      for (const c of A) {
        inc(H3,a+b+c); S.add(a+b-c);
        for (const d of A) inc(H4,a+b+c+d);
      }
    }
    for (const [a,x] of H2) for (const [b,y] of H2) inc(R4,a-b,x*y);
    for (let i=0;i<m;i++) for (let j=i+1;j<m;j++) for (let k=j+1;k<m;k++) for(let l=k+1;l<m;l++){
      const P=[i,j,k,l], sum=P.reduce((x,p)=>x+A[p],0);
      for(let u=0;u<m;u++) if(!P.includes(u)) for(let v=u+1;v<m;v++) if(!P.includes(v)){
        const t=sum-A[u]-A[v];
        if(!F.has(t)) F.set(t,[]); F.get(t).push([P,[u,v]]); blocks++;
      }
    }
    const E=new Map(); for (const [a,x] of H4) for (const [b,y] of H2) inc(E,a-b,x*y);
    E.set(4*(A[m-1]||0)+1,0);
    for (const [t,e] of E) {
      ++shifts; const f=F.get(t)||[]; if(f.length)++properShifts;maxProper=Math.max(maxProper,f.length);
      let corr=0,exc=0,excMass=0,zero=0,I=0;
      for(const x of S) if(S.has(t-x)) ++I;
      for (const a of A) for (const b of A) {
        const d=t-a-b,r=R4.get(d)||0; corr+=r;
        if (D.has(d)) {exc++;excMass+=r;if(d===0)zero++;}
        else check((2*B+Math.abs(d))*r<=4*m*B,"R4 interval");
      }
      check(e===corr && exc<=6*m && zero<=2 && excMass<=28*m*m,"ordered convolution");
      check(0<=e-48*f.length && e-48*f.length<=78*m*m,"exceptions");
      check(4*I-4*m*m<=e && e<=4*I+16*m*m,"reflection");
      if (f.length) {
        let deficits=0;
        for(let i=0;i<m;i++) for(let j=i+1;j<m;j++) {
          const U=new Set(),V=new Set();let n=0;
          for(const [P,Q] of f) if(P.includes(i)&&P.includes(j)){
            ++n;for(const p of P) if(p!==i&&p!==j) U.add(p);
            for(const q of Q) V.add(q);
          }
          const d=m-2-2*n;
          check(U.size===2*n && V.size===2*n && d>=0,"pair matching");
          let plus=0,minus=0;
          for(let u=0;u<m;u++) if(u!==i&&u!==j) {
            if(!U.has(u))plus+=A[u]; if(!V.has(u))minus+=A[u];
          }
          check(n*(A[i]+A[j]-t)===plus-minus && n*Math.abs(A[i]+A[j]-t)<=d*B,"complement");
          deficits+=d;++pairChecks;
        }
        check(2*deficits===m*(m-1)*(m-2)-24*f.length,"capacity accounting");
      }
    }
  }
  return {smallB3Sets:small,totalSets:sets.length,maxM,shifts,properBlocks:blocks,
    properShifts,maximumBlocksAtOneShift:maxProper,pairChecks,failures:0};
}

console.log(JSON.stringify(run()));
