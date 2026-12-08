'use strict';

// Exact integer conditional counts select a circular exterior template.
// Original coordinates are 0,...,p-1. The interval is 1,...,m.
function construct(p, m, t) {
  const q = p - m;
  const k = p.toString(2).length - 1;
  const ext = Array.from({length:q}, (_,i) => (m+1+i)%p);
  const index = new Map(ext.map((x,i) => [x,i]));
  const full = (1n << BigInt(q))-1n;
  const bit = i => 1n << BigInt(i);
  const rotate = a => ((a<<1n)&full) | (a>>BigInt(q-1));
  const square = a => a*a;
  if (2*k*p*q*q >= Number.MAX_SAFE_INTEGER || q**4 >= Number.MAX_SAFE_INTEGER) {
    throw Error('Example exceeds exact machine-integer threshold checks');
  }
  const violates = (hits, b, h) => square(q*hits - t*b) > 2*k*h*q*q;
  const choices = [[1n]];
  for (let n=1; n<=q; n++) {
    choices[n] = Array.from({length:n+1},(_,j) => (choices[n-1][j]||0n)+(choices[n-1][j-1]||0n));
  }
  const constraints = new Map();
  let rawAPs=0, retainedAPs=0;
  function eachAP(visit) {
    for (let a=0;a<p;a++) {
      visit(1,index.has(a)?1:0,index.has(a)?bit(index.get(a)):0n,a,0);
      for (let d=1;a+d<p;d++) {
        let mask=index.has(a)?bit(index.get(a)):0n, b=index.has(a)?1:0;
        for (let h=2,x=a+d;x<p;h++,x+=d) {
          if(index.has(x)) {mask|=bit(index.get(x)); b++}
          visit(h,b,mask,a,d);
        }
      }
    }
  }
  function active(b,h) {
    return violates(Math.max(0,t-(q-b)),b,h)||violates(Math.min(t,b),b,h);
  }
  eachAP((h,b,mask) => {
    rawAPs++;
    if(!active(b,h)) return;
    retainedAPs++;
    for(let j=0;j<q;j++,mask=rotate(mask)) {
      const old=constraints.get(mask);
      if(!old || h<old.h) constraints.set(mask,{mask,h,b,hits:0,left:b});
    }
  });
  const events=[...constraints.values()];
  function sumCounts(n,R,nextIndex,select) {
    const memo = new Map();
    let total=0n;
    const nextBit=nextIndex===null?0n:bit(nextIndex);
    for(const {b,h,mask,hits,left} of events) {
      const contains=(mask&nextBit)!==0n?1:0;
      const c=hits+contains*select, u=left-contains;
      const lo=Math.max(0,R-(n-u)), hi=Math.min(R,u);
      if(!violates(c+lo,b,h)&&!violates(c+hi,b,h)) continue;
      const key=[b,h,c,u].join(',');
      let contrib=memo.get(key);
      if(contrib===undefined) {
        contrib=0n;
        for(let j=lo;j<=hi;j++) if(violates(c+j,b,h)) contrib+=choices[u][j]*choices[n-u][R-j];
        memo.set(key,contrib);
      }
      total+=contrib;
    }
    return total;
  }
  let R=t, solution=0n, parent=sumCounts(q,t,null,0);
  const initial=parent.toString(), denominator=choices[q][t].toString(), selected=[], branchTrace=[];
  if(parent>=choices[q][t]) throw Error('Initial count not below total completions');
  for(let i=0;i<q;i++) {
    const n=q-i-1;
    const n0=R<=n?sumCounts(n,R,i,0):0n;
    const n1=R>0?sumCounts(n,R-1,i,1):0n;
    if(n0+n1!==parent) throw Error('Integer Pascal identity failed at '+i);
    const choose=R<=n && n0<choices[n][R]?0:1;
    const next=choose?n1:n0;
    if(R-choose<0||R-choose>n||next>=choices[n][R-choose]) throw Error('No valid child at '+i);
    if(choose) {solution|=bit(i);selected.push(ext[i])}
    branchTrace.push([i,choose,next.toString()]);
    for(const event of events) if((event.mask&bit(i))!==0n) {event.left--;event.hits+=choose}
    parent=next;R-=choose;
  }
  if(parent!==0n||R!==0) throw Error('Terminal event or size mismatch');
  const pop = n => {let total=0;while(n){n&=n-1n;total++}return total};
  // Check all raw original APs without relying on constraint deduplication.
  let activeChecks=0,worst=null,naiveWitness=null;
  const naive=bit(t)-1n;
  eachAP((h,b,mask,a,d)=>{
    if(!active(b,h)) return;
    for(let j=0;j<q;j++,mask=rotate(mask)) {
      const hit=pop(mask&solution), err=q*hit-t*b;
      if(violates(hit,b,h)) throw Error('Independent raw-AP test failed');
      activeChecks++;
      if(!worst||square(err)*worst.h>square(worst.err)*h) worst={a,d,h,b,rotation:j,hit,err};
      if(!naiveWitness&&violates(pop(mask&naive),b,h)) naiveWitness={a,d,h,b,rotation:j,hits:pop(mask&naive)};
    }
  });
  if(!naiveWitness) throw Error('Chosen instance does not separate the naive consecutive template');
  return {p,m,q,k,t,coordinates:'I=1,...,m; O=m+1,...,p-1,0 in cyclic order',rawAPs,
    rawAPRotationChecks:rawAPs*q,retainedAPs,activeChecks,distinctActiveConstraints:events.length,
    initialNumerator:initial,initialDenominator:denominator,terminalNumerator:parent.toString(),
    exactPascalIdentitiesChecked:q,selectedOriginalCoordinates:selected,worstAmongActive:worst,naiveWitness,
    complementaryTemplateSize:q-t,complementIdentity:'q*(b-hit)-(q-t)*b=-(q*hit-t*b)',branchTrace};
}
if (typeof module !== 'undefined' && require.main===module)
  process.stdout.write(JSON.stringify(construct(193,54,69),null,2)+'\n');
