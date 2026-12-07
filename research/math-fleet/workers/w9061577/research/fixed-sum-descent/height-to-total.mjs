const A=65n,E=210768n;
for(const B of [64000000000n,128000000000n,256000000000n]){
  const fits=t=> t**3n-t+E <= 6n*A*((B-A)**2n-(t+A)**2n);
  let lo=1n,hi=B;
  while(hi-lo>1n){const t=(lo+hi)/2n;if(fits(t))lo=t;else hi=t;}
  const odd=lo%2n?lo:lo-1n;
  if(!fits(odd)||fits(odd+2n))throw Error('boundary');
  console.log(JSON.stringify({pairMagnitudeAtLeast:Number(A),height:Number(B),lastOddTotal:Number(odd)}));
}
