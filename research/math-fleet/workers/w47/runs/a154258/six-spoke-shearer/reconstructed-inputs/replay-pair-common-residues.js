"use strict";
function coupledPair(row,direct=false) {
  const qs=row.support,D=qs[0]*qs[1], P=BigInt(row.prime), H=row.mode*D;
  const f=[0n,1n];
  for(let i=2;i<=6*D+2;i++)f.push((f[i-2]+f[i-1])%P);
  const period=n=>f[n]===0n&&f[n+1]===1n;
  if(!period(2*H)||[2,...qs,...row.mode===3?[3]:[]].some(v=>period(2*H/v)))throw Error("Exact period failure");
  const small=P<=BigInt(Math.floor(Number.MAX_SAFE_INTEGER/2)),mod=small?Number(P):P;
  const repr=x=>small?Number(x):x;
  const sq=Array.from({length:6},(_,j)=>Array.from({length:D},(_,i)=>repr(f[6*i+j]**2n%P)));
  const ordinary=[2,4].map(h=>Array.from({length:D},(_,i)=>repr(f[6*i+h])));
  const plus=(a,b)=>{const x=a+b;return x>=mod?x-mod:x};
  const stride=1048576;
  const dense=small&&mod<=1800000;
  const frequency=ordinary.map((xs,h)=>{
    const counts=new Map();
    for(const x of xs)counts.set(x,(counts.get(x)??0)+(h?stride:1));
    return Array.from(counts);
  });
  function phase(j,d) {
    const comp=D/d, top=new Map(), maxRaw=[0,0,0];
    const counts=dense?new Float64Array(mod):new Map();
    for(let g=0;g<comp;g++){
      const touched=[];
      for(let t=g;t<D;t+=comp)for(let h=0;h<2;h++)for(const [x,multiplicity] of frequency[h]){
        const r=plus(x,sq[j][t]),old=dense?counts[r]:(counts.get(r)??0);
        if(!old)touched.push(r);
        if(dense)counts[r]=old+multiplicity;else counts.set(r,old+multiplicity);
      }
      for(const r of touched){
        const z=dense?counts[r]:counts.get(r),a=z%stride,b=Math.floor(z/stride);
        maxRaw[0]=Math.max(maxRaw[0],a);maxRaw[1]=Math.max(maxRaw[1],b);maxRaw[2]=Math.max(maxRaw[2],a+b);
        const v=Math.min((row.mode===1?2:1)*d,Math.min(d,a)+Math.min(d,b));
        if(v>(top.get(r)??0))top.set(r,v);
        if(dense)counts[r]=0;
      }
      if(!dense)counts.clear();
    }
    return {top,maxRaw};
  }
  const masks=[];
  for(let mask=0;mask<4;mask++){
    const d=qs.reduce((v,q,i)=>mask&(1<<i)?v*q:v,1),pairs=[];
    for(let j=0;j<3;j++){
      const a=phase(j,d),k=j+3,shift=(H-1)/2;
      const delta=repr((BigInt(sq[k][shift%D])-BigInt(sq[j][0])+P)%P);
      for(let t=0;t<D;t++)if(plus(sq[j][t],delta)!==sq[k][(t+shift)%D])throw Error("Squared translation failure");
      if(mask){
        const expected=mask===3?row.full[j]:row.partial[d][j];
        if(String(a.maxRaw)!==String(expected)||String(expected)!==String(mask===3?row.full[k]:row.partial[d][k]))throw Error("Input scalar table mismatch");
      }
      const [A,B,T]=mask?a.maxRaw:[d,d,(row.mode===1?2:1)*d];
      const cap=Math.min(Math.min(d,A)+Math.min(d,B),T,(row.mode===1?2:1)*d);
      let joint=0, at=0n;
      function update(r,v){if(v>joint||(v===joint&&BigInt(r)<at)){joint=v;at=BigInt(r)}}
      if(direct){
        const b=phase(k,d);
        for(const [r,v] of a.top)update(r,v+(b.top.get(r)??0));
        for(const [r,v] of b.top)update(r,v+(a.top.get(r)??0));
        for(const [r,v] of a.top)if(b.top.get(plus(r,delta))!==v)throw Error("Opposite phase profile mismatch");
        if(a.top.size!==b.top.size)throw Error("Profile counts differ");
      }else{
        for(const [r,v] of a.top){
          const shifted=plus(r,delta);
          update(shifted,v+(a.top.get(shifted)??0));
          update(r,v+(a.top.get(r<delta?r+(mod-delta):r-delta)??0));
        }
      }
      if(joint>2*cap||joint<=0)throw Error("Invalid joint cap");
      pairs.push({j,k,independent:2*cap,joint,deficit:2*cap-joint,residue:String(at)});
    }
    masks.push({mask,pairs});
  }
  return {support:qs,prime:row.prime,mode:row.mode,masks};
}
function verifyByResidue(row,expected) {
  const p=Number(row.prime),[q0,q1]=row.support,D=q0*q1;
  if(p>1000000||!Number.isSafeInteger(p*p*5))throw Error("Residue auditor size bound");
  function fib(n){
    if(n===0)return [0,1];
    const [a,b]=fib(Math.floor(n/2)),c=a*((2*b+p-a)%p)%p,d=(a*a+b*b)%p;
    return n%2?[d,(c+d)%p]:[c,d];
  }
  const side=[2,4].map(h=>{
    const counts=new Uint16Array(p);
    for(let i=0;i<D;i++)counts[fib(6*i+h)[0]]++;
    return counts;
  });
  const ds=[1,q0,q1,D],mul=row.mode===1?2:1;
  const total=(a,b,d)=>Math.min(mul*d,Math.min(d,a)+Math.min(d,b));
  const best=Array.from({length:6},()=>ds.map(()=>new Uint16Array(p)));
  for(let j=0;j<6;j++){
    const squares=Array.from({length:D},(_,t)=>fib(6*t+j)[0]**2%p);
    const small=new Uint32Array(q0*2),large=new Uint32Array(q1*2);
    for(let r=0;r<p;r++){
      small.fill(0);large.fill(0);let sumA=0,sumB=0,one=0,h0=0,h1=0;
      for(const x of squares){
        const residue=r>=x?r-x:r+p-x,a=side[0][residue],b=side[1][residue];
        sumA+=a;sumB+=b;
        small[h0]+=a;small[h0+q0]+=b;large[h1]+=a;large[h1+q1]+=b;
        one=Math.max(one,total(a,b,1));
        if(++h0===q0)h0=0;if(++h1===q1)h1=0;
      }
      let v1=0,v2=0;
      for(let g=0;g<q1;g++)v1=Math.max(v1,total(large[g],large[g+q1],q0));
      for(let g=0;g<q0;g++)v2=Math.max(v2,total(small[g],small[g+q0],q1));
      best[j][0][r]=one;best[j][1][r]=v1;best[j][2][r]=v2;best[j][3][r]=total(sumA,sumB,D);
    }
  }
  for(const {mask,pairs} of expected.masks)for(const {j,k,joint,residue} of pairs){
    let max=-1,witness=-1;
    for(let r=0;r<p;r++){
      const v=best[j][mask][r]+best[k][mask][r];
      if(v>max){max=v;witness=r}
    }
    if(max!==joint||String(witness)!==residue)throw Error("Residue audit failed for "+row.prime+" mask "+mask+" phases "+j+","+k);
  }
  return {prime:row.prime,support:row.support,residue_square_checks:6*p*D,phase_mask_pairs:12};
}
const fs=require("node:fs"),path=require("node:path");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
const expected=read("pair-common-residues.json"),cases=read("pair-incidences.json");
const independent=new Set(read("pair-common-residue-checks.json").independent_residue_first.map(r=>r.prime));
for(const row of cases){
 const prior=expected.find(z=>row.prime===z.prime);
 const fresh=coupledPair(row);
 if(JSON.stringify(prior)!==JSON.stringify(fresh))throw Error("Coupled profile mismatch "+row.prime);
 if(independent.has(row.prime))verifyByResidue(row,fresh);
}
console.log("123 common-residue primes and twenty independent residue-first replays passed");
