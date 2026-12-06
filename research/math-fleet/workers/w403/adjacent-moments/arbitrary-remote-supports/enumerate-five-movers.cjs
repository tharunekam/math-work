'use strict';

// Independent enumeration: form elementary symmetric coefficients first then test
// every odd exceptional binary mask of weight at most five. No simultaneous mask tree.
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
  for (const [k,H] of [[8,"empty"],[9,44],[10,48],[11,"incompatible"],[12,51],[13,56],[14,64],[15,58],[16,73],[17,74],[18,71],[19,"incompatible"],[20,77],[21,"incompatible"],[22,93],[23,"incompatible"],[24,93],[25,88],[26,99],[27,"incompatible"],[28,113],[29,104],[30,107],[31,109]]) {
    const j=5, f=oddFactorial(k),g=oddFactorial(7);
    let s=0;while(s<3 && (k+1)%2**(s+1)===0)s++;
    const mod=2n**BigInt(s+1);
    if((f-g)%mod!==0n) {if(H!=='incompatible')throw Error('wrong first residues');rows.push({k,initialModulus:Number(mod),ordinaryResidue:Number(f%mod),exceptionalResidue:Number(g%mod)});continue;}
    if(H==='empty'){if(k!==8 || f!==g || s!==0)throw Error('empty case');rows.push({k,status:'empty'});continue;}
    let C=[],B=[];
    for(let h=1;h<H;h++){
      const z=2n**BigInt(h),sol=[];
      for(const ca of [C,[...C,z]])for(const be of [B,[...B,z]]) {
        if ((evalMoment(1,ca)-evalMoment(3,be))%(2n*z)!==0n)continue;
        if ((f*evalMoment(k+1,ca)-g*evalMoment(j+3,be))%(BigInt(2**(s+1))*z)===0n)sol.push([ca,be]);
      }
      if(sol.length!==1)throw Error('independent base digit');
      [C,B]=sol[0];
    }
    const N=2n**BigInt(H),x=evalMoment(2,C)%N,y=3n*evalMoment(4,B)%N;
    // Enumerate exceptional masks, compute their unique ordinary residue.
    let q=1n;
    for(let i=1;i<H;i++){const b=1n<<BigInt(i);if ((x*q-y)&b)q+=b;}
    if(x*q%N!==y)throw Error('inverse ratio');
    const shifts=Array.from({length:H},(_,i)=>q*(1n<<BigInt(i))%N);let examined=0,least=H;
    function enumerate(start,left,product){
      examined++;least=Math.min(least,pc(product));
      if (left===0)return;
      for(let i=start;i<H;i++)enumerate(i+1,left-1,(product+shifts[i])%N);
    }
    enumerate(1,4,q);
    if(least<=k)throw Error('ordinary mask survivor');
    rows.push({k,H,examined,minimumOrdinaryPopcount:least,x:x.toString(),y:y.toString()});
  }
  return rows;
}
console.log(JSON.stringify(independent(),null,2));
