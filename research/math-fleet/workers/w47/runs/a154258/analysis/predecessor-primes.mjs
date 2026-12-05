function verifyFamily(bound=2500000){
  const prime=new Uint8Array(bound+1).fill(1);prime[0]=prime[1]=0;
  for(let p=2;p*p<=bound;p++)if(prime[p])for(let j=p*p;j<=bound;j+=p)prime[j]=0;
  const F=[0,1];while(F.at(-1)<bound)F.push(F.at(-1)+F.at(-2));
  const squares=new Map();for(let i=2;F[i]**2<=bound;i++)if(F[i]%2)squares.set(F[i]**2,i);
  let last=[],best={count:0};
  for(let y=4;y+13<=bound;y++){
    if(y===4)last=[3];if(prime[y])last.unshift(y);if(last.length>10)last.pop();
    if(prime[y+1]||prime[y+2]||prime[y+3])continue;
    const indices=[];for(const p of last){const t=squares.get(y-p);if(t===undefined)break;indices.push(t)}
    let j=3;while(j+1<=13&&!prime[y+j+1])j++;
    if(indices.length>best.count||indices.length===best.count&&j>best.gap)best={y,count:indices.length,gap:j,primes:last.slice(0,indices.length),squaredIndices:indices,rows:F.slice(2,8).filter(z=>z<=j)};
  }
  return best;
}
const actual=verifyFamily();
const expected={"y":11528,"count":3,"gap":13,"primes":[11527,11519,11503],"squaredIndices":[2,4,5],"rows":[1,2,3,5,8,13]};
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("Unexpected interval or Fibonacci witnesses");
console.log(JSON.stringify(actual));
