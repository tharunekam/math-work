function momentExact(exponents,d){let a=[1n];for(const e of exponents){const w=1n<<BigInt(e);a.push(0n);for(let j=a.length-1;j>=1;j--)a[j]+=w*a[j-1];}let v=a.at(-1);for(let j=a.length-2;j>=0;j--)v=a[j]+BigInt(j+d)*v;return v;}
function bitlen(n){return n.toString(2).length;}
function checkPair(R,B){
  const M=1n<<BigInt(R), A=1n+9n*M+24n*M*M,C=3n+36n*M+120n*M*M;
  const positions=[R,R+3,2*R+3],shortest=2*R+4,small=[],matches=[];
  if(B<shortest)throw Error('empty range');
  let cap=4*R+32,mask,coeff,E=positions.reduce((a,b)=>a+b),top=0,steps=0,probes=0;
  let prefixes=[];const cBits=bitlen(C);
  function add(e){const n=coeff.length,w=BigInt(e),cut=cap;
    if(n*(n+1)/2<cut) coeff.push(0n);
    for(let i=coeff.length-1;i>0;i--)coeff[i]=(coeff[i]+(coeff[i-1]<<w))&mask;
  }
  function rebuild(){mask=(1n<<BigInt(cap))-1n;coeff=[1n];for(const e of positions)add(e);}
  rebuild();
  while(E<B+cBits+1){
    let z=coeff.at(-1);for(let i=coeff.length-2;i>=0;i--)z=(coeff[i]+BigInt(i+1)*z)&mask;
    const resid=(z-A)&mask;
    if(!resid){cap*=2;rebuild();continue;}
    const e=bitlen(resid&-resid)-1;
    if(e<=positions.at(-1))throw Error('forced exponent failed to advance');
    top=Math.max(top,e);steps++;
    if(e>B)break;
    if(e>=shortest && E<e+cBits+1){
      probes++;const z=momentExact(positions,1);if(z===A+(C<<BigInt(e)))matches.push(e);
      if(prefixes.length<6)prefixes.push([e,E,positions.length]);
    }
    positions.push(e);E+=e;add(e);
  }
  return {R,B,steps,largest_forced_exponent:top,sum_exponents:E,direct_comparisons:probes,matches,first_comparisons:prefixes};
}
function upperPair(R,B){
  const M=1n<<BigInt(R),A=1n+3n*M,C=9n+36n*M,D=24n+120n*M;
  const H=bitlen(A+C+D),positions=[R,R+1],matches=[];
  let min=R+2,cap=3*R+20,mask,coeff,E=2*R+1,steps=0,gaps=0,lookups=0,top=0;
  if(B<min)throw Error('empty range');
  function add(e){const n=coeff.length,w=BigInt(e);if(n*(n+1)/2<cap)coeff.push(0n);
    for(let i=coeff.length-1;i>0;i--)coeff[i]=(coeff[i]+(coeff[i-1]<<w))&mask;}
  function rebuild(){mask=(1n<<BigInt(cap))-1n;coeff=[1n];for(const e of positions)add(e);}
  rebuild();
  while(min<=B && E<2*B+H){
    let z=coeff.at(-1);for(let i=coeff.length-2;i>=0;i--)z=(coeff[i]+BigInt(i+1)*z)&mask;
    const resid=(z-A)&mask;if(!resid){cap*=2;rebuild();continue;}
    const e=bitlen(resid&-resid)-1;
    if(e<min)throw Error('nonincreasing inverse');
    steps++;top=Math.max(top,e);const hi=Math.min(e,B);
    if(E<2*hi+H){
      gaps++;const v=momentExact(positions,1),w=momentExact(positions,2);
      if(v<=A)throw Error('low prefix did not overshoot');
      function f(j){const b=1n<<BigInt(j);lookups++;return (D*b+C-w)*b+A-v;}
      let lo=min,rr=Math.min(e-1,B);
      while(lo<rr){const m=Math.floor((lo+rr)/2);if(f(m)<0n)lo=m+1;else rr=m;}
      if(lo<=Math.min(e-1,B)&&f(lo)===0n)matches.push({K:lo,high:lo});
      if(e<=B){const b=1n<<BigInt(e),delta=A+(C+D*b)*b-v;
        if(!delta)matches.push({K:e,high:null});
        else if(delta>0n&&delta%w===0n){const high=delta/w;
          if(high>=b && (high&(high-1n))===0n)matches.push({K:e,high:bitlen(high)-1});}}
    }
    if(e>=B)break;
    positions.push(e);E+=e;min=e+1;add(e);
  }
  return {R,B,steps,largest_forced_exponent:top,sum_exponents:E,nontrivial_gaps:gaps,direct_comparisons:lookups,matches};
}
function cutoffLow(R){return R<10?0:Math.floor((7*R*R+13*R-10)/2);}
function cutoffHigh(R){return R<10?0:Math.floor((5*R*R+11*R-10)/4);}
function scan(H,a=1,b=H){const lo=[],hi=[];
  for(let R=a;R<=b && (cutoffLow(R)<H||cutoffHigh(R)<H-1);R++){
    if(cutoffLow(R)<H)lo.push(checkPair(R,H));
    if(cutoffHigh(R)<H-1)hi.push(upperPair(R,H-1));
  }
  return {H,a,b,lo,hi};
}
function directDecode(xs){const y=momentExact(xs,3);let P=[],v=1n;
  while(v<y){const delta=y-v,e=bitlen(delta&-delta)-1;
    if(P.length&&P.at(-1)>=e)throw Error('decoder did not advance');P.push(e);v=momentExact(P,1);}
  return v===y?P:null;
}
function selfTest(){let direct=0,early=0;for(let R=1;R<=32;R++){
  const B=160,foundL=[],foundU=[];
  for(let K=R+2;K<=B;K++){
    if(directDecode([R,R+1,K]))foundL.push(K);
    if(directDecode([R,K,K+1]))foundU.push(K);direct+=2;
    if(K<2*R+4)early++;
  }
  if(foundL.some(K=>K<2*R+4))throw Error('small lower gap');
  if(JSON.stringify(foundL)!==JSON.stringify(checkPair(R,B).matches))throw Error('lower mismatch');
  if(JSON.stringify(foundU)!==JSON.stringify(upperPair(R,B).matches.map(x=>x.K)))throw Error('upper mismatch');
}return {direct,early};}

module.exports={checkPair,upperPair,momentExact,selfTest,scan};
if(require.main===module){const [H,a,b]=process.argv.slice(2).map(Number);console.log(JSON.stringify({selftest:selfTest(),...scan(H,a||1,b||H)}));}
