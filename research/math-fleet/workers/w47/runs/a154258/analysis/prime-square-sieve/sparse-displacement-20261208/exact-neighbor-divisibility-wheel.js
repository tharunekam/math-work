"use strict";
function modularNeighborCensus(primes,J){
 const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b,seq=p=>{const f=[0];let x=0,y=1;for(let k=1;k<=6*p*p;k++){
   const z=(x+y)%p;x=y;y=z;if(!x&&y===1)return f;f.push(x);}throw Error("period");};
 const periods=primes.map(seq),T=periods.reduce((s,f)=>lcm(s,f.length),3),words=Math.ceil(T/32),R=2*J,L=2*R*words;
 const bit=(k)=>1<<(k%32),positions=new Uint32Array(words),ties=new Uint32Array(words);
 for(let k=0;k<T;k++){if(k%3===0)positions[k>>>5]|=bit(k);if(k%3===1)ties[k>>>5]|=bit(k);}
 function shifts(k){
    const ans=[];let n=k;for(let j=0;j<J;j++){do{n--;}while((n%3===0)!==(k%3===0));ans.push(n);}
    n=k;for(let j=0;j<J;j++){do{n++;}while((n%3===0)!==(k%3===0));ans.push(n);}return ans;
 }
 const ds=Array.from({length:T},(_,k)=>shifts(k+3*T));
 const mats=primes.map((p,a)=>{
  for(let x=2;x*x<=p;x++)if(p%x===0)throw Error("nonprime");const F=periods[a],P=F.length;
  const sq=[...new Set(Array.from({length:p-1},(_,i)=>(i+1)**2%p))].sort((a,b)=>a-b),sets=sq.map(()=>new Uint32Array(L));
  const qi=new Map(sq.map((s,i)=>[s,i]));for(let k=0;k<T;k++)for(let j=0;j<R;j++){
    let z=ds[k][j]%P;for(let e=1;e<=2;e++){
      let v=((F[z]**e-F[k%P]**e)%p+p)%p,idx=qi.get(v);
      if(idx!==undefined)sets[idx][((e-1)*R+j)*words+(k>>>5)]|=bit(k);
    }
  }return {p,period:P,sq,sets};
 });
 const pop=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 const min=Array(J+1).fill(null),max=Array(J+1).fill(null),den=16*T/3;
 const trail=[new Uint32Array(L),...mats.map(()=>new Uint32Array(L))],choice=[];let cases=0;
 function collect(layer){
  if(layer===mats.length){
   const x=trail[layer],sum=Array(J+1).fill(0);
   for(let e=0;e<2;e++)for(let w=0;w<words;w++){
     const loc=e*R*words+w,low=x[loc],up=x[loc+J*words],popw=v=>3*pop(v)-pop(v&positions[w]);
     const closest=e===0?(low&(~ties[w]|up)):low;sum[0]+=popw(closest);
     let v=-1;for(let j=0;j<J;j++){v&=x[loc+j*words]&x[loc+(J+j)*words];sum[1+j]+=popw(v);}
   }
   for(let j=0;j<=J;j++){if(!min[j]||sum[j]<min[j].n)min[j]={n:sum[j],squares:choice.slice()};if(!max[j]||sum[j]>max[j].n)max[j]={n:sum[j],squares:choice.slice()};}
   cases++;return;
  }
  const prev=trail[layer],next=trail[layer+1],m=mats[layer];
  for(let n=0;n<m.sq.length;n++){const set=m.sets[n];for(let w=0;w<L;w++)next[w]=prev[w]|set[w];choice[layer]=m.sq[n];collect(layer+1);}
 }
 collect(0);
 function verify(mr,sigma){
  const sums=Array(J+1).fill(0);
  for(let k=0;k<T;k++)for(let e=1;e<=2;e++){const v=ds[k].map(alt=>primes.some((p,i)=>{
    let f=periods[i];return (mr[i]+f[k%f.length]**e-f[alt%f.length]**e)%p===0;})),weight=k%3===0?2:3;
    if(v[0]&&(!(e===1&&k%3===1)||v[J]))sums[0]+=weight;
    for(let j=1;j<=J;j++)if(v.slice(0,j).every(Boolean)&&v.slice(J,J+j).every(Boolean))sums[j]+=weight;
  }return sums[sigma];
 }
 for(let j=0;j<=J;j++)for(const row of [min[j],max[j]])if(verify(row.squares,j)!==row.n)throw Error("direct finite check");
 return {primes,periods:periods.map(f=>f.length),T,prime_square_classes:cases,layers:J,denominator:den,events:["nearest distance (both directions required for ties)",...Array.from({length:J},(_,i)=>"first "+(i+1)+" on each side")],min,max};
}
if(typeof module!=="undefined")module.exports={modularNeighborCensus};
