"use strict";
const {allFourSpeedCandidates,atomicPairFilter}=require("./verify-primitive-four.cjs");
function consistent(input,bits) {
  const n=input[0].length-1, mask=2**bits-1;
 for(const row of input){let a=0;for(let j=0;j<n;j++)a|=row[j];
   if((a===0 && row[n]!==0)||(a && (row[n]&((a&-a)-1))))return false;}
 const rows=input.map(r=>r.slice());
  const perm=Array.from({length:n},(_,i)=>i), ops=[], orders=[];
  const nu=x=> x ? 31-Math.clz32(x&-x) : bits;
  function reject(i) {
    const a=new Int32Array(rows.length);
    a[i]=1;
    for (let k=ops.length-1; k>=0; k--) {
      const [type,r,s,t]=ops[k];
      if (type===0) [a[r],a[s]]=[a[s],a[r]];
      else if (type===1) a[r]=Math.imul(a[r],t)&mask;
      else a[s]=(a[s]-Math.imul(a[r],t))&mask;
    }
    const check=Array(n+1).fill(0);
    for (let r=0; r<input.length; r++) if(a[r]) {
      for(let c=0; c<=n; c++) check[c]=(check[c]+Math.imul(a[r],input[r][c]))&mask;
    }
    if (nu(check[n])>=Math.min(...check.slice(0,n).map(nu))) throw Error("invalid rejected row certificate");
    return false;
  }
  for (let i=0;i<n;i++) {
    let best=bits,br=-1,bc=-1;
    for(let r=i;r<rows.length && best;r++) for(let c=i;c<n;c++) {
      const k=nu(rows[r][c]);
      if(k<best){best=k;br=r;bc=c;if(!k)break;}
    }
    if(br<0) break;
    if(br!==i) { [rows[br],rows[i]]=[rows[i],rows[br]]; ops.push([0,br,i,0]); }
    if(bc!==i) {
      [perm[bc],perm[i]]=[perm[i],perm[bc]];
      for(const row of rows) [row[bc],row[i]]=[row[i],row[bc]];
    }
    const pivot=rows[i], odd=pivot[i]>>best;
    let inv=1;
    for(let j=1;j<bits;j*=2) inv=Math.imul(inv,2-Math.imul(odd,inv))&mask;
    for(let c=i;c<=n;c++) pivot[c]=Math.imul(pivot[c],inv)&mask;
    ops.push([1,i,0,inv]);
    if(pivot[n]%(2**best)) return reject(i);
    for(let r=i+1;r<rows.length;r++) {
      const t=rows[r][i]>>best;
      if(!t)continue;
      for(let c=i;c<=n;c++) rows[r][c]=(rows[r][c]-Math.imul(t,pivot[c]))&mask;
      ops.push([2,r,i,t]);
    }
    orders.push(best);
  }
  for(let r=orders.length;r<rows.length;r++) if(rows[r][n]) return reject(r);
  const y=Array(n).fill(0), x=Array(n);
  for(let i=orders.length-1;i>=0;i--) {
    let rhs=rows[i][n];
    for(let j=i+1;j<n;j++) rhs=(rhs-Math.imul(rows[i][j],y[j]))&mask;
    if(rhs%(2**orders[i])) throw Error("inexact modular division");
    y[i]=rhs>>orders[i];
  }
  for(let i=0;i<n;i++) x[perm[i]]=y[i];
  for(const r of input) {
    let z=0;
    for(let i=0;i<n;i++) z=(z+Math.imul(r[i],x[i]))&mask;
    if(z!==r[n]) throw Error("invalid modular extension");
  }
  const parities=[];
  for(let f=0; f<2**(n-orders.length); f++) {
    const parity=Array(n).fill(0);
    for(let j=orders.length;j<n;j++) parity[j]=(f>>(j-orders.length))&1;
    for(let i=orders.length-1;i>=0;i--){
      let z=(rows[i][n]>>orders[i])&1;
      for(let j=i+1;j<n;j++){
        if(rows[i][j]%(2**orders[i]))throw Error("pivot divisibility");
        z^=((rows[i][j]>>orders[i])&1)*parity[j];
      }
      parity[i]=z;
    }
    let flag=0;for(let i=0;i<n;i++)flag|=parity[i]<<perm[i];
    parities.push(flag);
  }
  return parities;
}



function evaluator4(s,D,H,F) {
  const big=H>28, bit=2**Math.min(H,28)-1, mask=(1n<<BigInt(H))-1n;
  const esc=new Map(),bases=new Map();
  function es(m){
    if(esc.has(m))return esc.get(m);
    const a=[big?1n:1];
    for(let j=0;j<30;j++)if(m&(1<<j)) {
      a.push(big?0n:0);
      for(let i=a.length-1;i;i--)a[i]=big?(a[i]+(a[i-1]<<BigInt(j)))&mask:(a[i]+(a[i-1]<<j))&bit;
    }
    esc.set(m,a);return a;
  }
  function base(d,C){
    const key=C*5+d;if(bases.has(key))return bases.get(key);
    const e=es(C),v=[];let rising=big?1n:1;
    for(let n=0;n*s[1]<=D && rising;n++){
      let a=big?1n:1,b=big?1n:1;
      for(let i=1;i<e.length;i++) {
        if(big){b=(b*BigInt(d+n+i-1))&mask; a=(a+b*e[i])&mask;}
        else{b=Math.imul(b,d+n+i-1)&bit;a=(a+Math.imul(b,e[i]))&bit;}
      }
      if(big){v.push((a*rising)&mask);rising=(rising*BigInt(d+n))&mask;}
      else {v.push(Math.imul(a,rising)&bit);rising=Math.imul(rising,d+n)&bit;}
    }
    bases.set(key,v);return v;
  }
  return function(d,R){
    const [C,M1,M2,M3,M4]=R,[o,p,q,r,t]=s,c=base(d,C),a=es(M1),b=es(M2),w=es(M3),y=es(M4);
    const out=big?Array(D+1).fill(0n):new Int32Array(D+1),len=c.length;
    for(let i=0;i<a.length&&i<len&&i*p<=D;i++)for(let j=0;j<b.length&&i+j<len&&i*p+j*q<=D;j++){
      const ab=big?(a[i]*b[j])&mask:Math.imul(a[i],b[j]);
      for(let k=0;k<w.length&&i+j+k<len&&i*p+j*q+k*r<=D;k++){
        const abc=big?(ab*w[k])&mask:Math.imul(ab,w[k]),start=i*p+j*q+k*r;
        for(let l=0;l<y.length&&i+j+k+l<len&&start+l*t<=D;l++){
          const g=start+l*t,carry=i*F[p]+j*F[q]+k*F[r]+l*F[t]-F[g];
          if(carry>=H)continue;
          if(big)out[g]=(out[g]+((abc*y[l]*c[i+j+k+l])<<BigInt(carry)))&mask;
          else out[g]=(out[g]+(Math.imul(Math.imul(abc,y[l]),c[i+j+k+l])<<carry))&bit;
        }
      }
    }
    return out;
  };
}
function qphases(s){
 const m=new Map();
 for(const v of s)for(let i=0;i<v;i++){
  let a=i,b=v;while(b)[a,b]=[b,a%b];
  const z=[i/a,v/a];m.set(z.join('/'),z);
 }
 return [...m.values()];
}
function qcheck(speeds,D,[a,b],cap=60000) {
 const s=[0,...speeds],F=Array.from({length:D+1},(_,g)=>Math.ceil(a*g/b));
 let front=[],ledger=[];
 for(let z=1;z<16;z++){
   const left=[0,...speeds.map((v,i)=>(z>>i)&1)];
   if(speeds.some((v,i)=>a*v%b===0&&left[i+1]))front.push([...left,...left]);
 }
 for(let h=1;h<=24;h++){
  if(front.length>cap)return{a,b,ledger,cappedAt:h};
  const highEval=evaluator4(s,D,2*h,F), hiMask=2**h-1,fullNum=2**Math.min(2*h,28)-1,fullBig=2n**BigInt(2*h)-1n;
  const turns=Array.from({length:D+1},(_,g)=>s.map(t=>g<t?0:2**(F[t]+F[g-t]-F[g])));
  const next=[];let viable=0;
  for(const row of front){
      const O=row.slice(0,5), E=row.slice(5),P=highEval(1,O),T=highEval(3,E),U=highEval(2,O),V=highEval(4,E);
      const equations=[];
      if(h<=14){
       for(let g=0;g<=D;g++){
        const x=(T[g]-P[g])&fullNum;if(x&hiMask)throw Error('low mismatch');
        equations.push([...s.map((t,i)=>t>g?0:(turns[g][i]*U[g-t])&hiMask),
         ...s.map((t,i)=>t>g?0:(-3*turns[g][i]*V[g-t])&hiMask),x>>h]);
       }
      }else {
       const mask=BigInt(hiMask);
       for(let g=0;g<=D;g++){
        const x=(T[g]-P[g])&fullBig;if(x&mask)throw Error('high mismatch');
        equations.push([...s.map((t,i)=>t>g?0:Number((BigInt(turns[g][i])*U[g-t])&mask)),
         ...s.map((t,i)=>t>g?0:Number((BigInt(-3*turns[g][i])*V[g-t])&mask)),Number(x>>BigInt(h))]);
       }
      }

   const lifts=consistent(equations,h);
   if(lifts){viable++;for(const flag of lifts)next.push(row.map((v,i)=>v+(((flag>>i)&1)*2**h)));}
  }
  ledger.push([h,front.length,viable,next.length]);
  if(!next.length)return{a,b,ledger,closed:true};
  front=next;
 }
 return{a,b,ledger,cappedAt:25};
}
function qrun(v,cap){
 const D=4*v[3],runs=qphases(v).map(ph=>qcheck(v,D,ph,cap));
 return {v,D,runs,closed:runs.every(r=>r.closed)};
}

function testProjections() {
 let state=57621,total=0,permitted=0;
 function next(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return ((state>>>12)%n);}
 for(let h=1;h<=4;h++)for(let n=1;n<=3;n++)for(let rep=0;rep<250;rep++){
   const M=2**h,mask=M-1,r=1+next(5),rows=Array.from({length:r},()=>Array.from({length:n+1},()=>next(M)));
   const actual=new Set(consistent(rows,h)||[]), truth=new Set(), v=Array(n).fill(0);
   function recur(i){
     if(i<n){for(let x=0;x<M;x++){v[i]=x;recur(i+1);}return;}
     if(rows.every(row=>row[n]===row.slice(0,n).reduce((z,c,j)=>(z+c*v[j])&mask,0)))truth.add(v.reduce((s,x,j)=>s+((x&1)<<j),0));
   }
   recur(0);if(actual.size!==truth.size||[...truth].some(x=>!actual.has(x)))throw Error("projection discrepancy");
   total++;permitted+=actual.size;
 }
 return {systems:total,totalAllowedParityWords:permitted};
}

function verifyMomentAssembly() {
  let seed=417323,entries=0,derivativeEntries=0;
  function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%n;}
  for(let rep=0;rep<180;rep++){
    const v=[1+next(3),4+next(4),9+next(4),13+next(7)], speeds=[0,...v],
      D=4*v[3], options=qphases(v), [a,b]=options[next(options.length)],
      F=Array.from({length:D+1},(_,g)=>Math.ceil(a*g/b)), d=1+next(4), h=4+next(4);
    const row=[2*next(4),...v.map(()=>next(8))], items=[];
    for(let i=0;i<5;i++)for(let j=0;j<4;j++)if(row[i]&(1<<j))items.push([speeds[i],j+F[speeds[i]]]);
    const raw=Array(D+1).fill(0n);
    function subset(i,g,k,m) {
      if(g>D)return;
      if(i===items.length){raw[g]+=m;return;}
      subset(i+1,g,k,m);
      subset(i+1,g+items[i][0],k+1,(m*BigInt(d+k))<<BigInt(items[i][1]));
    }
    subset(0,0,0,1n);
    for(const prec of [h,32]) {
      const mask=2n**BigInt(prec)-1n, calc=evaluator4(speeds,D,prec,F)(d,row);
      for(let g=0;g<=D;g++) {
        const denominator=2n**BigInt(F[g]);if(raw[g]%denominator)throw Error("phase division");
        if((raw[g]/denominator&mask)!==BigInt(calc[g]))throw Error("four-speed coefficient");
        entries++;
      }
    }
    const gain=speeds.map(()=>next(2**h)), lifted=row.map((m,i)=>m+gain[i]*2**h);
    const prec=2*h, mask=2n**BigInt(prec)-1n, poly=evaluator4(speeds,D,prec,F);
    const P=poly(d,row), slope=poly(d+1,row), Q=poly(d,lifted);
    for(let g=0;g<=D;g++){
      let predicted=BigInt(P[g]);
      for(let i=0;i<speeds.length;i++)if(g>=speeds[i])predicted+=
        BigInt(d*gain[i])*BigInt(slope[g-speeds[i]])<<BigInt(h+F[speeds[i]]+F[g-speeds[i]]-F[g]);
      if((predicted&mask)!==BigInt(Q[g]))throw Error("four-speed high-word column");
      derivativeEntries++;
    }
  }
  return {examples:180,entries,derivativeEntries};
}
function runAll() {
 const spectra=allFourSpeedCandidates().result.filter(atomicPairFilter);
 const phases=[],bySpectrum=[];
 let systems=0,peak=0,precision=0,phaseCount=0;
 for(const v of spectra){
  const r=qrun(v,180000);
  if(!r.closed)throw Error("unclosed spectrum "+v.join(","));
  const detail=r.runs.map(phase=>[phase.a,phase.b,2*phase.ledger.at(-1)[0],
    phase.ledger.reduce((n,x)=>n+x[1],0),Math.max(...phase.ledger.map(x=>x[1]))]);
  const n=detail.reduce((total,x)=>total+x[3],0), m=Math.max(...detail.map(x=>x[4])), h=Math.max(...detail.map(x=>x[2]));
  systems+=n;peak=Math.max(peak,m);precision=Math.max(precision,h);phaseCount+=detail.length;
  bySpectrum.push([v,detail.length,h,n,m]);phases.push([v,detail]);
 }
 if(process.argv.includes("--phases")){
  for(const row of phases)console.log(JSON.stringify(row));
 }else{
  console.log(JSON.stringify({spectra:spectra.length,phases:phaseCount,systems,maxFrontier:peak,maxClosingPrecision:precision,
   projectionTest:testProjections(),coefficientTest:verifyMomentAssembly(),bySpectrum},null,2));
 }
}
if(process.argv.includes("--audit"))console.log(JSON.stringify({projectionTest:testProjections(),coefficientTest:verifyMomentAssembly()},null,2));
else runAll();
