'use strict';

function replay(bits=192, maxGap=256, multiple=10, differenceMax=null) {
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  function odd(n){return n/(n&-n);}
  function v(n){return (n&-n).toString(2).length-1;}
  // Independent elementary symmetric expansion, with all terms of degree
  // above cap divisible by the modulus for distinct positive exponents.
  function mask(order,power,goal,source) {
    const d=BigInt(order), prec=BigInt(power+v(d)+1), mod=(1n<<prec)-1n;
    const cap=Math.ceil(Math.sqrt(2*Number(prec)))+2;
    const es=Array(cap+1).fill(0n), rf=[1n], A=[];
    es[0]=1n; for(let j=1;j<=cap;j++)rf.push(rf[j-1]*(d+BigInt(j-1))&mod);
    let total=1n;
    for(let e=1;e<=power;e++){
      const yes=source?source.has(e):((goal-total)>>BigInt(e+v(d)))&1n;
      if(!yes)continue;
      A.push(e);
      for(let j=cap;j>=1;j--)es[j]=(es[j]+(es[j-1]<<BigInt(e)))&mod;
      total=es.reduce((s,x,j)=>s+x*rf[j],0n)&mod;
    }
    return [A,total];
  }
  function invOdd(f,p){const mod=(1n<<BigInt(p))-1n;let z=1n;for(let i=1;i<p;i*=2)z=z*(2n-f*z)&mod;return z;}
  function reverse(A){return A.reduce((s,x)=>s+(1n<<BigInt(bits-x)),0n);}
  const counts={unstableGaps:0,stableGaps:0,orientedDifferences:0,noCoherentPhase:0,universalBound:0,prefixExcludes:0,unresolved:0}, rows=[];
  for(let g=20;g<=maxGap;g+=2){
    let F=1n,V=0; for(let i=2n;i<BigInt(g);i++){F*=odd(i);V+=v(i);}
    if((F-1n)%(1n<<BigInt(v(BigInt(g))+1))){counts.unstableGaps++;continue;}
    counts.stableGaps++;
    const [E]=mask(g,bits,invOdd(F,bits+v(BigInt(g))+1));
    for(const a of [0,2]){
      const b=2-a,sigma=g+a-b-1,h0=V+a-1;
      const target=mask(b+1,bits,0n,new Set(E))[1];
      const [D]=mask(a+1,bits,target), U=reverse(D)-reverse(E);
      const dmax=differenceMax===null?multiple*sigma:differenceMax+a-b;
      for(let d=sigma+3;d<=dmax;d+=2){
        counts.orientedDifferences++;
        let kind;
        if(BigInt(h0)%gcd(BigInt(d),BigInt(sigma)))kind='noCoherentPhase';
        else {
          let L=1n;const en=BigInt(d-sigma-1),de=BigInt(d);
          for(let j=1n;j*BigInt(sigma)<de;j++){
            let num=1n,den=j;
            for(let t=0n;t<j-1n;t++){num*=j*en-t*de;den*=de*(t+1n);}
            const ad=num>=0n?num:-num, od=odd(den/gcd(den,ad));
            L=L/gcd(L,od)*od;
          }
          if(2n*L<=de)kind='universalBound';
          else {
            const z=de<<BigInt(bits), u0=((L*z/2n+L*U)%z+z)%z;
            kind=(u0>L&&z-u0>L)?'prefixExcludes':'unresolved';
          }
        }
        counts[kind]++;rows.push([g,a,d,kind].join(',')+'\n');
      }
    }
  }
  return {counts,rows:rows.join('')};
}
if(typeof module!=='undefined')module.exports={replay};
if(typeof require!=='undefined'&&require.main===module){
  const {counts,rows}=process.argv.includes('--uniform')?replay(1024,1022,10,1024):replay();
  console.log(JSON.stringify({...counts,rowSHA256:require('node:crypto').createHash('sha256').update(rows).digest('hex')},null,2));
}
