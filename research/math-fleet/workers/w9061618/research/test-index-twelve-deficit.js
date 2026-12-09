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
console.log(JSON.stringify({volume_pairs:pairs,overlap_pairs:active,hard_rows:hard,odd_block_compatible_hard_rows:physicalHard,
  compatible_first_shells:first,max_physical_saving:largest,exact_unbounded_witnesses:5000,integer_unit_quotients:checkedQuotients}));