(function replay() {
  const W=360360,M=2730656728800,P=84650358592800,L=50678171;
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(v,s)=>{if(!v)throw Error(s)};
  function gcd(a,b){a=Math.abs(a);while(b){const c=a%b;a=b;b=c}return a}
  function pow(a,e,m){let b=BigInt(a)%BigInt(m),k=BigInt(e),v=1n,z=BigInt(m);while(k){if(k&1n)v=v*b%z;b=b*b%z;k>>=1n}return Number(v)}
  function endpoint(a,e,m){return ((17*pow(30*a,e,m)+2*pow(a,4,m)-2)%m+m)%m}
  function pairedTau(n){let ans=0;for(let d=1;d*d<=n;d++)if(n%d===0)ans+=d*d===n?1:2;return ans}
  function smoothTau(n){let ans=1;for(const p of [2,3,5,7,11,13,17,19,23]){let a=1;while(n%p===0){n/=p;a++}ans*=a}check(n===1,"smooth divisor");return ans}
  const units=[],wheel=[],crt=[];
  for(let a=1;a<W;a++)if(gcd(a,W)===1){units.push(a);if(endpoint(a,(a-1)%60+60,W)===0)wheel.push(a);if(a%4===3&&a%9===8&&a%5===1&&[2,5].includes(a%7)&&[5,6].includes(a%11)&&[2,11].includes(a%13))crt.push(a)}
  check(eq(wheel,crt)&&wheel.length===16,"wheel");
  const r17=[],rows31=[],bad31=[],ties14=[],ties30=[];
  for(let a=1;a<17;a++)if([0,11,13,14,15,16].includes((2*pow(a,4,17)+15)%17))r17.push(a);
  for(let a=1;a<31;a++){const v=endpoint(a,10,31);rows31.push(v);if([3,8,10,16].includes(v))bad31.push(a);if(v===14)ties14.push(a);if(v===30)ties30.push(a)}
  check(eq(r17,[1,2,4,8,9,13,15,16])&&eq(bad31,[2,6,11,13,14,17,18,20,25,29])&&eq(ties14,[12,19])&&eq(ties30,[9,22]),"residue tables");
  const lift17={};
  for(const e of [2,6]){lift17[e]=[];for(let a=0;a<289;a++)if([2,8,9,15].includes(a%17)&&(17*pow(30*a,e,289)+2*pow(a,4,289)-32)%289===0)lift17[e].push(a)}
  check(eq(lift17,{2:[15,144,145,274],6:[8,19,270,281]}),"lift17");
  const lift25=[];for(let a=0;a<25;a++)if(a%5===1&&(pow(a,4,25)+9)%25===0)lift25.push(a);
  check(eq(lift25,[11]),"lift25");
  check(gcd(L,P)===1&&P===31*M,"progression");
  let trial=0;for(let d=2;d*d<=L;d++){check(L%d!==0,"prime seed");trial++}
  for(const e of [8,18,20,6,10,12,272,18,22,30])check(P%e===0,"period");
  const N=endpoint(L,L-1,M),cut=2*smoothTau(M);
  check(N===2555650056960&&cut===13824&&endpoint(L,L-1,31)===30&&N%17===13,"seed residues");
  for(let j=1;j<cut;j++)check(2*smoothTau(gcd(N-j,M))<=j+2,"paired "+j);
  check(pairedTau(30*17*31)===32&&17n*570n**18n>BigInt((30*17*31)**2+30),"actual failure");
  for(const [a,k] of [[3,3],[8,8],[10,10],[16,16]])check(2*pairedTau(a*31)>k+2,"single shift");
  for(const [a,k,ps] of [[434,14,[2,7,31]],[930,30,[2,3,5,31]],[510,30,[2,3,5,17]]])for(const p of ps)check(2*pairedTau(a*p)>k+2,"repeat margin");
  return {actual_bad_shift:30,actual_lower:64,budget:32,endpoint_residue:N,lift17,mod17_survive:r17,mod31_bad:bad31,mod31_values:rows31,modulus:M,paired_shifts_checked:cut-1,period:P,seed:L,trial_divisors:trial,wheel,wheel_units:units.length};
})()
