"use strict";
// Every selected A/B/C/F/P packet provides five distinct primes at least T75.
// The separate universally large spare at T163 consumes its own position.
function terminalWithFivePrimaries(low,bits,end,allow,oneChild=false){
  const min=1n<<BigInt(bits-2),r=min+(13313n-min%39936n+39936n)%39936n;
  const cutoff=(1n<<BigInt(end))-1n,huge=(1n<<163n)-1n,H=1n<<400n;
  if(end>bits+7)throw Error("coefficient bound exceeded");
  let n=4194304n,den=4196191n;
  for(const q of low.map(BigInt)){n*=q+1n;den*=q;}
  const roots=[];
  for(let k=4n;k*r-1n<cutoff;k*=4n)if(allow(k))roots.push(k*r-1n);
  if(oneChild && 8n*r-3n<cutoff)roots.push(8n*r-3n);
  const other=32-low.length-1-roots.length; const num=Math.min(5,other),S=(1n<<75n)-1n;
  n*=(H+1n)**5n*(r*r+1n)*(huge+1n)*(cutoff+1n)**BigInt(other-num)*(S+1n)**BigInt(num);
  den*=H**5n*r*r*huge*cutoff**BigInt(other-num)*S**BigInt(num);
  for(const q of roots){n*=q+1n;den*=q;}
  return {possible:n>=den,roots:roots.map(String)};
}
module.exports={terminalWithFivePrimaries};
