'use strict';

function factorialOdd(n) {
  let f=1n;
  for(let i=2;i<=n;i++){let u=BigInt(i);while(!(u&1n))u>>=1n;f*=u;}
  return f;
}
function v2(x){let r=0;while(x%2===0){r++;x/=2;}return r;}
function moment(d,mask) {
  const exponents=[];
  for(let i=1;i<=6;i++)if(mask&(1<<(i-1)))exponents.push(1n<<BigInt(i));
  const e=[1n];
  for(const z of exponents){e.push(0n);for(let r=e.length-1;r>0;r--)e[r]+=z*e[r-1];}
  let f=1n,m=1n;
  for(let r=1;r<e.length;r++){f*=BigInt(d+r-1);m+=f*e[r];}
  return m;
}
function run() {
  let increments=0,twoRowTests=0,endpointPairs=0,parityExclusions=0;
  const moments=Array.from({length:35},(_,d)=>d?Array.from({length:64},(_,m)=>moment(d,m)):[]);
  for(let d=1;d<=33;d++)for(let e=1;e<=6;e++)for(let lower=0;lower<2**(e-1);lower++){
    const flag=2**(e-1),change=moments[d][lower+flag]-moments[d][lower],s=v2(d);
    if(change!==BigInt(d)*BigInt(2**e)*moments[d+1][lower])throw Error('insertion');
    if(change%(1n<<BigInt(e+s+1))!==(1n<<BigInt(e+s)))throw Error('low bit');
    increments++;
  }
  const representatives=[[5,6],[6,5],[4,12]];
  for(const [d,f] of representatives)for(const [u,v] of representatives){
    const expected=Math.sign(v2(d)-v2(f))!==Math.sign(v2(u)-v2(v));
    for(let e=1;e<=5;e++)for(let C=0;C<2**(e-1);C++)for(let B=0;B<2**(e-1);B++){
      const seen=new Set();
      function symbol(i,j,c,b){
        const level=1n<<BigInt(e+Math.min(v2(i),v2(j)));
        const z=factorialOdd(i-1)*(moments[i][c]-moments[i][C])
               -factorialOdd(j-1)*(moments[j][b]-moments[j][B]);
        if(z%level)throw Error('premature difference');
        return Number(z/level&1n);
      }
      for(const c of [C,C+2**(e-1)])for(const b of [B,B+2**(e-1)])seen.add(symbol(d,f,c,b)+2*symbol(u,v,c,b));
      if((seen.size===4)!==expected)throw Error('row rank');
      twoRowTests++;
    }
  }
  const positive=[];
  for(let k=15;k<=96;k++)for(let j=13;j<=96;j++){
    const a=k+1,b=j+3,z=Math.min(a,b);
    if(a===b || (z&(z-1)) || v2(a)!==v2(b))continue;
    if(Math.max(a,b)%z || Math.max(a,b)<3*z)throw Error('terminal multiple');
    positive.push([k,j]);endpointPairs++;
  }
  for(const [k,j] of positive)for(const [l,h] of positive){
    if((k+l+1)%2!==1 || (j+h+3)%2!==1)throw Error('two-direction obstruction');
    parityExclusions++;
  }
  return {insertions:increments,liftTables:twoRowTests,properFacePairs:endpointPairs,twoDirectionParityTests:parityExclusions};
}
console.log(JSON.stringify(run(),null,2));