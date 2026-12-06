"use strict";
function makeTargets(known,periods,N){
 const T=10080,p=new Uint8Array(N+1);p[0]=1;for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)p[n]^=p[n-k];
 const offsets=[],piv=new Map();let dim=0;
 for(const q of periods){offsets.push(dim);dim+=q;}
 const row=n=>periods.reduce((m,q,j)=>m|(1n<<BigInt(offsets[j]+n%q)),0n),one=1n<<BigInt(dim);
 for(let n=0;n<known.length;n++)if(known[n]){
  let y=row(n)|(known[n]<0?one:0n);
  for(let j=0;j<dim;j++)if(y&(1n<<BigInt(j))){if(!piv.has(j)){piv.set(j,y);y=0n;break;}y^=piv.get(j);}
  if(y===one)return {inconsistent:n};
 }
 const free=Array.from({length:dim},(_,j)=>j).filter(j=>!piv.has(j));
 const constants=1n<<BigInt(free.length),x=Array(dim).fill(0n);
 free.forEach((j,t)=>x[j]=1n<<BigInt(t));
 for(let j=dim-1;j>=0;j--)if(piv.has(j)){
  let v=piv.get(j);x[j]=(v&one)?constants:0n;for(let h=j+1;h<dim;h++)if(v&(1n<<BigInt(h)))x[j]^=x[h];
 }
 const forms=Array.from({length:N+1},(_,n)=>!p[n]?0n:periods.reduce((s,q,j)=>s^x[offsets[j]+n%q],0n));
 const columns=free.map((_,j)=>forms.reduce((v,f,n)=>v|((f>>BigInt(j)&1n)<<BigInt(n)),0n));
 const linear=new Map(),basis=[],param=[];
 columns.forEach((c,j)=>{let a=c;for(let n=0;n<=N;n++)if(a&(1n<<BigInt(n))){if(!linear.has(n)){linear.set(n,a);basis.push(c);param.push(j);return;}a^=linear.get(n);}});
 const base=forms.reduce((s,f,n)=>s|((f&constants)?(1n<<BigInt(n)):0n),0n);
 return {N,periods,rank:piv.size,free:free.length,outputDimension:basis.length,parameterDirections:param,
  target(i){let v=base;basis.forEach((b,j)=>{if(i>>j&1)v^=b;});return Array.from(p,(bit,n)=>bit*(v&(1n<<BigInt(n))?-1:1));},
  words(i){let chosen=constants;param.forEach((q,j)=>{if(i>>j&1)chosen|=1n<<BigInt(q);});
   const bit=f=>{let y=f&chosen,z=0;while(y){y&=y-1n;z^=1;}return z?-1:1;};
   return periods.map((q,j)=>Array.from({length:q},(_,r)=>bit(x[offsets[j]+r])));
  }
 };
}
module.exports={makeTargets};