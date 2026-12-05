// Exact zero test in Z[lambda], lambda^2-11lambda+1=0, lambda>10.
// Terms have shape {e: BigInt, a: BigInt, b: BigInt} for (a+b*lambda)*lambda^e.
function sparseQuadraticZero(terms) {
  const abs=x=>x<0n?-x:x;
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c+11n*b*d];
  const pow=e=>{let v=[1n,0n],b=[0n,1n];while(e){if(e%2n)v=mul(v,b);b=mul(b,b);e/=2n;}return v;};
  const arr=terms.filter(t=>t.a||t.b).slice().sort((s,t)=>s.e<t.e?-1:s.e>t.e?1:0);
  if(!arr.length)return {zero:true,gap:0,clusters:[]};
  const A=arr.reduce((v,t)=>v+abs(t.a)+11n*abs(t.b),0n);
  const Ac=arr.reduce((v,t)=>v+abs(t.a)+abs(t.b),0n);
  let ten=1n,gap=0n;
  while(ten<=A*Ac){ten*=10n;gap++;}
  const clusters=[];let block=[];
  for(const item of arr){if(block.length&&item.e-block.at(-1).e>=gap){clusters.push(block);block=[];}block.push(item);}
  if(block.length)clusters.push(block);
  const sums=clusters.map(xs=>{let s=[0n,0n];for(const x of xs){const p=mul([x.a,x.b],pow(x.e-xs[0].e));s=[s[0]+p[0],s[1]+p[1]];}return s;});
  return {zero:sums.every(s=>!s[0]&&!s[1]),gap:Number(gap),clusters:sums.map(s=>s.map(String))};
}

function verifySparseQuadraticZero(){
  const term=(e,a,b=0n)=>({e:BigInt(e),a:BigInt(a),b:BigInt(b)});
  const direct=t=>{const m=t.reduce((a,x)=>x.e<a?x.e:a,t[0].e);let a=0n,b=0n;for(const x of t){let A=x.a,B=x.b;for(let i=m;i<x.e;i++)[A,B]=[-B,A+11n*B];a+=A;b+=B;}return !a&&!b;};
  let random=19043;const next=()=>{random=(random*48271)%2147483647;return random;};
  let yes=0,no=0;
  for(let i=0;i<3000;i++){
    const t=[];for(let k=0;k<4;k++){const e=next()%39-21,a=next()%17-8,b=next()%17-8;
      t.push(term(e,a,b),term(e+1,-11*a,-11*b),term(e+2,a,b));}
    if(i%2)t.push(term(next()%57-30,1));
    const got=sparseQuadraticZero(t).zero;if(got!==direct(t))throw Error('small comparison');if(got)yes++;else no++;
  }
  const N=10n**100n,far=[term(-N,1),term(1n-N,-11),term(2n-N,1),term(N,2,-3),term(N+1n,-22,33),term(N+2n,2,-3)];
  const passed=sparseQuadraticZero(far),failed=sparseQuadraticZero([...far,term(0,1)]);
  if(!passed.zero||failed.zero||passed.clusters.length!==2||failed.clusters.length!==3)throw Error('remote clusters');
  return{direct_comparisons:yes+no,true:yes,false:no,extreme_exponent_digits:101,true_extreme:passed,false_extreme:failed};
}

console.log(JSON.stringify(verifySparseQuadraticZero(),null,2));
