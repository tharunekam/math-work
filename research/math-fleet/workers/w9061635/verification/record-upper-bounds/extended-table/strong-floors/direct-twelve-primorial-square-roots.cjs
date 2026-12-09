function exhaustiveSquareRoots(k, high) {
  const upper=BigInt(high),cap=upper*(upper+1n),primes=[];
  for(let x=2;primes.length<k;x++)if(primes.every(p=>x%p))primes.push(x);
  const first=primes.slice(0,k-1).reduce((a,p)=>a*BigInt(p),1n);
  const limit=Number(cap/first);
  for(let n=primes.at(-1)+1;n<=limit;n++){
    let prime=true;for(const p of primes){if(p*p>n)break;if(n%p===0){prime=false;break;}}
    if(prime)primes.push(n);
  }
  const p=primes.map(BigInt),mins=p.map((_,i)=>{const a=[1n];for(let j=i;j<p.length&&j<i+k;j++)a.push(a.at(-1)*p[j]);return a});
  let count=0,supports=0,solutions=[];
  function squareRoot(value) {
    const guess=BigInt(Math.floor(Math.sqrt(Number(value))));
    let x=(guess+value/guess)/2n+1n;
    for(;;){const y=(x+value/x)/2n;if(y>=x)break;x=y;}
    const square=x*x;
    if(square>value||(x+1n)*(x+1n)<=value)throw Error("invalid integer square root");
    return square===value?x:null;
  }
  function visit(i,needed,product,remaining){
    if(needed===0){supports++;for(let q=1n;q<=remaining;q++){count++;const value=4n*product*q+1n,r=squareRoot(value);if(r!==null)solutions.push({m:String((r-1n)/2n),product:String(product),multiple:String(q)});}return;}
    if(i+needed>p.length||mins[i][needed]>remaining)return;
    visit(i+1,needed-1,product*p[i],remaining/p[i]);
    visit(i+1,needed,product,remaining);
  }
  visit(0,k,1n,cap);return {k,upper:String(upper),supports,count,solutions};
}
if (require.main === module) {
  const [degree, upper] = process.argv.slice(2);
  console.log(JSON.stringify(exhaustiveSquareRoots(Number(degree), upper), null, 2));
}
module.exports = {exhaustiveSquareRoots};
