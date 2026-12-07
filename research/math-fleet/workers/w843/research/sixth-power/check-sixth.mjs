import assert from "node:assert/strict";
const F=n=>n-Math.floor(n/2)-Math.floor(n/3)-Math.floor(n/5)+Math.floor(n/30);
for(let n=0;n<30000;n++){assert.equal(F(n),F(n%30));assert(F(n)===0||F(n)===1);}
for(let n=1;n<6;n++)assert.equal(F(n),1);
function choose(n,k){let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;}
const jump=Array(3001).fill(1n);
for(let p=2;p<=3000;p++){
  let prime=true;for(let d=2;d*d<=p;d++)if(p%d===0){prime=false;break;}
  if(prime)for(let pk=p;pk<=3000;pk*=p)jump[pk]=BigInt(p);
}
const L=[1n];for(let i=1;i<=3000;i++)L.push(L[i-1]*jump[i]);
for(let m=1;m<=100;m++){
  const a=choose(30*m,15*m),b=choose(15*m,10*m),c=choose(6*m,m);
  assert(a<=2n**BigInt(30*m));assert(b*2n**BigInt(10*m)<=3n**BigInt(15*m));assert(c>=6n**BigInt(m));
  assert.equal(a*b%c,0n);const ratio=a*b/c;
  assert.equal(ratio%(L[30*m]/L[5*m]),0n);assert(ratio<=(2n**19n*3n**14n)**BigInt(m));
}
assert(33n**36n>=3n*32n**36n);
assert((1280n+3n)**256n*11n>20n*1280n**256n);
assert((25600n+29n)**256n*3n>4n*25600n**256n);
assert(209*29<6100);
const R=(n,d=1n)=>[n,d],add=([a,b],[c,d])=>[a*d+c*b,b*d],mul=([a,b],[c,d])=>[a*c,b*d];
const less=([a,b],[c,d])=>a*d<c*b;
const s=R(5n,6n),loss2=R(5n**3n,3n*6n**3n),loss4=R(5n**5n,40n*6n**5n);
const far=R(2n*81n*3n**4n*56n,256n*56n**4n*53n);
const budgets=[[s,0,9],[R(71n,100n),1,8],[R(35n,100n),3,6]].map(([terminal,t,f])=>
  [terminal,mul(R(BigInt(t)),loss2),mul(R(BigInt(f)),loss4),far].reduce(add));
for(const q of budgets)assert(less(q,R(511n,512n)));
const regimes=[[3840,20813],[768,4245],[384,2126]];
for(const [r,e]of regimes){
  assert(3*e<=17*r);
  assert(2n**BigInt(e)*108n**BigInt(r/3)<2n**BigInt(9*r));
}
for(let m=17;m<2049;m++){
  let sum=0n;
  for(let j=1;j<m;j++){
    const rank=j<=9?4n:4n+2n*BigInt(Math.floor((j-1)/2));
    sum+=rank*2n**BigInt(m-j);
  }
  assert(384n*sum<=1543n*2n**BigInt(m));
}
console.log(JSON.stringify({checked_staircase_inputs:30000,factorial_lcm_cases:100,rank_identities:2032,
  budgets:budgets.map(([n,d])=>Number(n)/Number(d)),
  degree_six_power_bounds:regimes,canonical_large_cutoff:"2^65536",uniform_constant:"2^65554",
  formal_status:"mathematical derivation; kernel verdict pending"},null,2));
