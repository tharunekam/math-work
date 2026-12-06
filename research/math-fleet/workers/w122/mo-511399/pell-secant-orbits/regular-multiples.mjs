function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function check(){const failedTriples=[],positiveDoublesWithT=[],positiveTriples=[];for(const x of [12n,48n])for(let b=2n;b<=7n;b++){const p=b,s=1n+b,L=3n*p*x*x+4n*s*x+4n,Y=x*(p*p*x**4n-16n*p*x*x-16n*s*x-16n),delta=(x-3n)*L*L-9n*Y;if(!delta)throw Error('regular partner');failedTriples.push([Number(b),Number(x),String(delta)]);}
 for(let a=1n;a<64n;a++)for(let b=a+1n;a*b<64n;b++)for(let x=1n;x<=9n;x++){const p=a*b,s=a+b,c=s+p*x,L=3n*p*x*x+4n*s*x+4n,D=(p*x*x-4n)**2n,N=8n*x*(p*x*x+2n*s*x+4n),T=p*c*x*x;
  if(x===1n&&c<=11n&&L%T===0n)positiveDoublesWithT.push([a,b,c,x,L/T].map(String));
  if(D&&N>0n&&N%D===0n){const y=N/D,F=(1n+a*y)*(1n+b*y)*(1n+c*y);if(sqrt(F)**2n!==F)throw Error('point');positiveTriples.push([a,b,c,x,y].map(String));}}
 return {failedTriples,positiveDoublesWithT,positiveTriples};}
console.log(JSON.stringify(check()));
