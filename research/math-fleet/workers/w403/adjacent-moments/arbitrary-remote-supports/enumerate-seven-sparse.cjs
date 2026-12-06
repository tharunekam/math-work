'use strict';

// Independent enumeration: form elementary symmetric coefficients first then test
// every odd ordinary binary mask of weight at most six. No simultaneous mask tree.
function oddFactorial(n) {
  let x=1n;
  for(let j=2;j<=n;j++){let a=BigInt(j);while(!(a&1n))a/=2n;x*=a;}
  return x;
}
function evalMoment(d,marks) {
  const E=[1n];
  for(const mark of marks) {E.push(0n);for(let h=E.length-1;h>0;h--)E[h]+=mark*E[h-1];}
  let y=E[0],f=1n;
  for(let h=1;h<E.length;h++){f*=BigInt(d+h-1);y+=f*E[h];}
  return y;
}
function independent() {
  const bitCounts=new Uint8Array(65536);
  for(let i=1;i<65536;i++)bitCounts[i]=bitCounts[Math.floor(i/2)]+i%2;
  function pc(x){let n=0;while(x){n+=bitCounts[Number(x%65536n)];x/=65536n;}return n;}
  const rows=[];
  for(const [j,H,s] of [[7,53,1],[8,45,0],[9,3,2],[10,55,0],[11,60,1],[12,65,0],[13,65,3]]) {
    const f=oddFactorial(7), g=oddFactorial(j+2);
    if ((f-g)%(2n**BigInt(s+1))!==0n) {
      if(j!==9)throw Error('unspecified initialization failure');
      rows.push({j,initialModulus:2**(s+1),ordinaryResidue:Number(f%(2n**BigInt(s+1))),exceptionalResidue:Number(g%(2n**BigInt(s+1)))});continue;
    }
    let C=[],B=[];
    for(let h=1;h<H;h++){
      const z=2n**BigInt(h),sol=[];
      for(const ca of [C,[...C,z]])for(const be of [B,[...B,z]]) {
        if ((evalMoment(1,ca)-evalMoment(3,be))%(2n*z)!==0n)continue;
        if ((f*evalMoment(8,ca)-g*evalMoment(j+3,be))%(BigInt(2**(s+1))*z)===0n)sol.push([ca,be]);
      }
      if(sol.length!==1)throw Error('independent base digit');
      [C,B]=sol[0];
    }
    const N=2n**BigInt(H), x=evalMoment(2,C)%N,y=3n*evalMoment(4,B)%N;
    // Accumulate the binary inverse one bit at a time.
    let q=1n;
    for(let i=1;i<H;i++){const b=1n<<BigInt(i);if ((y*q-x)&b)q+=b;}
    if(y*q%N!==x)throw Error('inverse ratio');
    const shifts=Array.from({length:H},(_,i)=>q*(1n<<BigInt(i))%N);let examined=0,least=H;
    function enumerate(start,left,product){
      examined++;least=Math.min(least,pc(product));
      if (left===0)return;
      for(let i=start;i<H;i++)enumerate(i+1,left-1,(product+shifts[i])%N);
    }
    enumerate(1,j===7?6:5,q);
    if(least<=j)throw Error('ordinary mask survivor');
    rows.push({j,H,examined,minimumExceptionalPopcount:least,x:x.toString(),y:y.toString()});
  }
  return rows;
}
console.log(JSON.stringify(independent(),null,2));