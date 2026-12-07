'use strict';
const assert=require('node:assert/strict');
function run(){
  const cases=[];
  for(const p of [5,7]){
    const q=p**3,mod=a=>((a%p)+p)%p;
    let A=0,B=0,C=0;
    find:for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=1;c<p;c++){
      let root=false;
      for(let x=0;x<p;x++)if(mod(x**3+a*x*x+b*x+c)===0){root=true;break}
      if(!root){[A,B,C]=[a,b,c];break find}
    }
    assert(C>0);
    const digits=Array.from({length:q},(_,x)=>[x%p,Math.floor(x/p)%p,Math.floor(x/p/p)]);
    const add=new Uint16Array(q*q), mul=new Uint16Array(q*q);
    for(let i=0;i<q;i++)for(let j=0;j<q;j++){
      const x=digits[i],y=digits[j],d=[0,0,0,0,0];
      for(let k=0;k<3;k++)for(let l=0;l<3;l++)d[k+l]+=x[k]*y[l];
      for(let k=4;k>=3;k--){d[k-1]-=A*d[k];d[k-2]-=B*d[k];d[k-3]-=C*d[k]}
      mul[i*q+j]=mod(d[0])+p*mod(d[1])+p*p*mod(d[2]);
      add[i*q+j]=(x[0]+y[0])%p+p*((x[1]+y[1])%p)+p*p*((x[2]+y[2])%p);
    }
    function power(x,k){let z=1;while(k){if(k%2)z=mul[z*q+x];x=mul[x*q+x];k=Math.floor(k/2)}return z}
    const pts=Array.from({length:q},(_,x)=>[x,power(x,2*p),power(x,3*p*p)]);
    const bits=new Uint8Array(Math.ceil(q**3/8));let triples=0;
    for(let i=0;i<q;i++)for(let j=i;j<q;j++){
      const a=pts[i].map((x,k)=>add[x*q+pts[j][k]]);
      for(let k=j;k<q;k++){
        const b=pts[k],v=add[a[0]*q+b[0]]+q*add[a[1]*q+b[1]]+q*q*add[a[2]*q+b[2]];
        const mask=1<<(v%8),slot=Math.floor(v/8);
        assert(!(bits[slot]&mask));bits[slot]|=mask;triples++;
      }
    }
    const fibreMaxByDirection={};
    for(let pivot=0;pivot<3;pivot++){
      const ix=[0,1,2].filter(i=>i!==pivot);
      for(let a=0;a<(ix[0]>pivot?q:1);a++)for(let b=0;b<(ix[1]>pivot?q:1);b++){
        const hist=new Uint16Array(q);let mx=0;
        for(const x of pts){
          const z=add[add[x[pivot]*q+mul[a*q+x[ix[0]]]]*q+mul[b*q+x[ix[1]]]];
          if(++hist[z]>mx)mx=hist[z];
        }
        assert(mx<=27);fibreMaxByDirection[mx]=(fibreMaxByDirection[mx]||0)+1;
      }
    }
    const exponentKey=(i,j,k)=>{let z=i+2*p*j+3*p*p*k;return z?1+(z-1)%(q-1):0};
    let firstPolynomialDegree;
    for(let d=1;d<=p;d++){
      const seen=new Set;let duplicate=false;
      for(let i=0;i<=d;i++)for(let j=0;j<=d-i;j++)for(let k=0;k<=d-i-j;k++){
        const z=exponentKey(i,j,k);if(seen.has(z))duplicate=true;seen.add(z);
      }
      if(duplicate){firstPolynomialDegree=d;break}
    }
    assert.equal(firstPolynomialDegree,p);
    const traces=Array(p).fill(0);
    for(const [x,y,z] of pts){
      const w=add[add[power(x,6)*q+power(y,3)]*q+power(z,2)];
      assert(w<p);traces[w]++;
    }
    cases.push({p,q,cubic:[C,B,A,1],triples,firstPolynomialDegree,fibreMaxByDirection,sixthPowerTraceCounts:traces});
  }
  return cases;
}
if(typeof module!=='undefined' && module.exports){module.exports=run;if(require.main===module)console.log(JSON.stringify(run(),null,2));}