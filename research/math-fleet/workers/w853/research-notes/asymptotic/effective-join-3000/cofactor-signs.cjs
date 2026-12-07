"use strict";
function verify(){
  const rows=[];
  const countBits=n=>{let r=0;while(n){n&=n-1;r++;}return r;};
  for(let n=4;n<=8;n++){
    const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0n:1n));
    // Three Hamiltonian cycles keep every row sum equal, and the label permutations break translation symmetry.
    for(let z=0;z<3;z++){
      const order=Array.from({length:n},(_,i)=>i);let seed=(12991+n)*(23+z);
      for(let i=n-1;i>0;i--){seed=(48271*seed)%2147483647;const j=seed%(i+1);[order[i],order[j]]=[order[j],order[i]];}
      for(let i=0;i<n;i++){const a=order[i],b=order[(i+1)%n];A[a][b]+=BigInt(2*z+1);A[b][a]+=BigInt(2*z+1);}
    }
    const c=A[0].reduce((a,b)=>a+b),full=(1<<n)-1,C=Array(n+1).fill(1n),memo=new Map();for(let i=1;i<=n;i++)C[i]=C[i-1]*c;
    if(!A.every(row=>row.reduce((a,b)=>a+b)===c))throw Error("row sum");
    function perm(I,J){const k=I*(1<<n)+J;if(memo.has(k))return memo.get(k);if(!I)return 1n;
      const ia=I&-I,a=31-Math.clz32(ia);let h=0n;
      for(let b=0;b<n;b++)if(J&(1<<b))h+=A[a][b]*perm(I^ia,J^(1<<b));
      memo.set(k,h);return h;
    }
    const p=perm(full,full);
    function M(I,J){return C[countBits(I)]*perm(full^I,full^J);}
    let checked=0;
    for(let r=1;r<=Math.min(4,n-2);r++){
      for(let I=0;I<=full;I++)if(countBits(I)===r-1)for(let J=0;J<=full;J++)if(countBits(J)===r){
        for(let a=0;a<n-1;a++){const b=a+1,mask=(1<<a)|(1<<b);if(I&mask)continue;
          const ab=I|mask;let incident=0n,centered=0n,restored=0n,square=0n,cross=0n;
          for(let d=0;d<n;d++){
            const dA=A[b][d]-A[a][d];if(J&(1<<d)){incident-=dA;continue;}
            let sum=A[a][d]+A[b][d];for(let x=0;x<n;x++)if(I&(1<<x))sum+=A[x][d];
            const child=M(ab,J|(1<<d));
            centered+=dA*(c*(child-p)-p*sum);
            restored+=dA*sum;square+=A[b][d]**2n-A[a][d]**2n;cross+=dA*(sum-A[a][d]-A[b][d]);
          }
          if(restored!==square+cross || c*c*(M(I|1<<a,J)-M(I|1<<b,J))-c*p*incident!==centered+p*restored)throw Error("incident or restored sign");
          checked++;
        }
      }
    }
    rows.push({n,integerRowSum:String(c),permanent:String(p),neighborIdentities:checked});
  }
  return rows;
}
function uniformTerminal(){
  const j=162n,limit=16n*(j+1n)**2n;
  const a=722n,b=1000n,l=1028n,g=1000n;
  const initial=2n*limit*(8n*limit*g*g)**2n*a**(j-5n)<l**4n*b**(j-5n);
  const decreases=a*(j+2n)**6n<b*(j+1n)**6n;
  if(!initial||!decreases)throw Error("unbounded truncation");
  return {firstBlock:j.toString(),exclusiveEndpoint:limit.toString(),initial,decreases};
}
module.exports={verify,uniformTerminal};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify({minorSigns:verify(),unboundedTerminal:uniformTerminal()},null,2));
