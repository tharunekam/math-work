const L=v=>Math.max(0,Math.floor(5*v/12)-1);
const D=v=>Math.max(0,Math.floor(5*v/12)-8);
const residue=v=>5*v%12;
let pairs=0,active=0,hard=0,first=0,physicalHard=0,largest=0;
for(let X=24;X<=4096;X++)for(let Y=12;Y<=X;Y++){
  pairs++;
  const sum=L(X)+L(Y), Q=sum-Y-1;
  if(Q<0)continue;
  active++;
  const delta=Math.max(0,2*sum-X-D(X));
  const exact=Math.max(0,X-120*Q-17*residue(X)-24*residue(Y)-24);
  if(84*delta!==exact)throw Error('exact integer deficit');
  if(delta>0){
    hard++;
    if(!(7*X<10*Y+48&&7*Y+36+12*Q<=5*X&&120*Q+24<X))throw Error('critical band');
    if(Q>=1){physicalHard++;largest=Math.max(largest,delta);}
  }
  if(Q>=1&&84*delta>Math.max(0,X-144))throw Error('physical bound');
  if(Q===1)first++;
}
let checkedQuotients=0;
for(let n=0;n<5000;n++){
  const X=144+84*n,Y=96+60*n,sum=L(X)+L(Y);
  if(sum-Y-1!==1||2*sum-X-D(X)!==n)throw Error('sharpness');
  if(n<150){
    const m=1n<<BigInt(Y),cap=1n<<BigInt(sum);
    for(const q of [m+1n,3n*m/2n-1n,2n*m-1n]){
      if(cap/(2n*q)!==1n)throw Error('nonunit first shell');
      checkedQuotients++;
    }
  }
}
let bonusCases=0,liftedCases=0,rationalCases=0;
for(let k=16;k<=700;k++)for(const w of [0,1,Math.ceil(Math.log2(k+1)),k,k+1])
  for(const rx of [0,1,5,10,11]){
    const X=k*(k+1)/2+rx, g=Math.floor((10*k+67+29*w+residue(X))/12);
    for(const P of [g-1,g,g+1,4*k]){
      const inequality=5*(X+2*k+4+w)<=12*Math.max(0,L(X)+P-2-2*w);
      if(inequality!==(g<=P))throw Error('minimum endpoint bonus');
      bonusCases++;
    }
    for(const Y of [Math.floor(0.67*X),Math.floor(0.7*X),Math.floor(5*X/7),X]){
      if(Y<12)continue;
      const P=g,T=Math.floor((10*Math.sqrt(2*Y)+80)/12);
      const Q=L(X)+P+L(Y)+T-Y-1;if(Q<0)continue;
      const loss=Math.max(0,2*(L(X)+P+L(Y)+T)-X-D(X)-P);
      const value=Math.max(0,X+204*P+288*T-120*Q-17*residue(X)-24*residue(Y)-24);
      if(84*loss!==value)throw Error('lifted row');
      liftedCases++;
    }
  }
for(let t=3;t<=301;t++)for(let z=1;z<=150;z++){
  const a=BigInt(t-2),b=BigInt(2*t),X=BigInt(120*z+t),Y=BigInt(47*z+3*t);
  const P=BigInt(z%41),T=BigInt(z%23),Lx=a*X/b-1n,M=a*Y/b-1n,rx=a*X%b,ry=a*Y%b;
  const Q=Lx+P+M+T-Y-1n,S=Lx+P+2n*(M+T)-X+7n;
  const left=b*(b-a)*S+b*b*X+2n*a*b*Q+(a+b)*rx+2n*b*ry+10n*a*b;
  const right=(a*a+2n*a*b)*X+b*(a+b)*P+2n*b*b*T+4n*b*b;
  if(left!==right||a*a+2n*a*b-b*b!==BigInt(t*t-12*t+4))throw Error('rational theorem');
  rationalCases++;
}
console.log(JSON.stringify({minimum_bonus_cases:bonusCases,lifted_rows:liftedCases,registered_rational_identities:rationalCases,volume_pairs:pairs,overlap_pairs:active,hard_rows:hard,odd_block_compatible_hard_rows:physicalHard,
  compatible_first_shells:first,max_physical_saving:largest,exact_unbounded_witnesses:5000,integer_unit_quotients:checkedQuotients}));