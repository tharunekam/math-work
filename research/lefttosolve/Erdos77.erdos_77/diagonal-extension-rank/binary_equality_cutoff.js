// Check the binary equality order against the finite lopsided Spencer certificate.
function choose(n,t){let v=1n;for(let i=1;i<=t;i++)v=v*(n-BigInt(t-i))/BigInt(i);return v}
let pass=[],fail=[];
for(let k=4;k<=514;k+=2){
  const h=k-2,K=k*(k-1)/2,n=BigInt(k-1)*((1n<<BigInt(h/2))+1n)+1n;
  const D=BigInt(K)*choose(n-2n,h);
  const need=1000000n*(1n<<BigInt(K));
  if(2718282n*(D+1n)<=need)pass.push(k);
  else {if(2718281n*(D+1n)<=need)throw Error("indeterminate degree comparison");fail.push(k);}
}
if(fail[fail.length-1]!==192||!pass.includes(194))throw Error("even threshold");
if(21n*BigInt(514*513/2)*97n**512n>=100n**512n)throw Error("tail");
console.log(JSON.stringify({tested_even:[4,514],last_finite_sufficient_criterion_failure:192,
  first_unbroken_even_pass:194,number_passes:pass.length,number_failures:fail.length,
  tail:"21*C(514,2)*(97/100)^512 < 1",exact_even_comparisons:pass.length+fail.length}));
