function verifyFamilyAtTwo() {
 const classes=[[1,0,0,16],[0,1,0,128],[1,1,0,16],[0,0,1,64],[1,0,1,16],[1,1,1,16]];
 let checks=0;
 for(const [i,j,k,m] of classes) {
  const mod=BigInt(m), sq=new Set();
  for(let z=0;z<m;z++)sq.add(BigInt(z*z%m));
  for(let u=1;u<2*m;u+=2){if(u%8!==3&&u%8!==5)continue;
   const U=BigInt(u),p=(U*U+1n)/2n,a=8n*p,d=(2n**BigInt(i))*(U**BigInt(j))*(p**BigInt(k)),b=-(2n**BigInt(4-i))*(U**BigInt(2-j))*(p**BigInt(2-k));
   function isSquare(v){return sq.has((v%mod+mod)%mod)}
   for(let w=0;w<m;w++){const t=BigInt(w)**2n;checks++;
    if(isSquare(d*t*t+a*t+b)||(!(w%2)&&isSquare(b*t*t+a*t+d)))throw Error('Surviving local point '+[u,i,j,k,m,w])
   }
  }
 }return checks
}

function checkReductions() {
  function pointCount(r,p) {
    const a=(1+r*r)%p;
    if((2*r*a)%p===0)throw Error('Bad prime');
    let count=1;
    for(let x=0;x<p;x++)for(let y=0;y<p;y++)
      if((y*y-x*(x*x-2*a*x+a**3))%p===0)count++;
    return count;
  }
  const tests=[[1,3,2],[1,5,4],[3,7,6],[3,11,14],[3,13,16],[5,3,2],[5,7,10]];
  for(const [r,p,n] of tests)if(pointCount(r,p)!==n)throw Error('Point count');
  return tests.length;
}

console.log({residueTests:verifyFamilyAtTwo(),finiteFields:checkReductions()});
