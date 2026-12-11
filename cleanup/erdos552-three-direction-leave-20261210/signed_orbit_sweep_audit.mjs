function audit(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const prime=p=>{for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>1};
 let primes=0,lengths=0,improved=0,nearImproved=0,sharpYes=0,sharpNo=0,orbitCount=0,directChecks=0,exhaustiveSets=0,capacityChecks=0,maxGain=0,best=null,examples=[];
 for(let p=7;p<=3000;p+=6){
  if(!prime(p))continue;primes++;const h=(p-1)/2,mod=x=>(x%p+p)%p,abs=x=>Math.min(mod(x),p-mod(x));
  let z=2;while((z*z+z+1)%p!==0)z++;let w=mod(-z),seen=new Set(),diff=new Int32Array(h+2),orbits=[];
  for(let i=1;i<=h;i++){if(seen.has(i))continue;let a=[i,abs(z*i),abs(z*z%p*i)].sort((a,b)=>a-b);assert(new Set(a).size===3,"orbit");a.forEach(x=>seen.add(x));diff[a[1]]++;diff[a[2]]--;orbits.push(a);orbitCount++;}
  assert(seen.size===h,"partition");
  let pen=0,prev=-1,caps=[],first=-1,last=-1;
  const sq=new Set();for(let i=1;i<p;i++)sq.add(i*i%p);let nonsq=2;while(sq.has(nonsq))nonsq++;
  let labelCycles=[];if(p<=199){let used=new Set();for(let i=1;i<p;i++){if(used.has(i))continue;let cyc=[],a=i;for(let j=0;j<6;j++){cyc.push(a);used.add(a);a=a*w%p;}assert(a===i&&new Set(cyc).size===6,"label cycle");labelCycles.push(cyc);}}
  for(let L=0;L<=h;L++){
   pen+=diff[L];let K=p-1-2*L-2*pen;assert(K>=0&&K<=p-1&&K%2===0,"capacity");assert(prev<0||K<=prev,"monotone");prev=K;caps.push(K);lengths++;
   if(p%12===7&&L<h){if(pen===0)sharpYes++;else sharpNo++;}
   if(pen>0){if(first<0)first=L;last=L;}
   if(p<=199){let direct=[];for(let scale of [1,nonsq]){let S=new Set();for(let j=1;j<=L;j++){S.add(mod(scale*j));S.add(mod(-scale*j));}let cap=0;for(let cyc of labelCycles){let t=cyc.filter(a=>S.has(mod(-a*a))).length;assert(t%2===0,"bad pairs");cap+=t===0?6:t===2?4:0;}direct.push(cap);}assert(direct[0]+direct[1]===2*K,"two scale average");if(p%12===7)assert(direct[0]===K&&direct[1]===K,"scale exact");directChecks++;}
  }
  let L=0;for(let k=p-1;k>=2;k-=2){while(L<h&&caps[L+1]>=k)L++;let old=Math.max(Math.floor((p-1-k)/3),Math.min(Math.floor(Math.sqrt((p-1)/3)),Math.floor((p-1-k)/2)));if(L>old){improved++;if(p-1-k<=100)nearImproved++;if(L-old>maxGain){maxGain=L-old;best={p,k,L,old};}}}
  if(p%12===7&&p<=31){
   let maxima=new Int32Array(h+1);
   for(let mask=0;mask<2**(h+1);mask++){let D=[];if(mask%2)D.push(0);for(let i=1;i<=h;i++)if(Math.floor(mask/2**i)%2)D.push(i,p-i);if(!D.length)continue;exhaustiveSets++;let S=new Set();for(let a of D)for(let b of D)if(a!==b)S.add(abs(a-b));let K=0;for(let a of orbits){let t=a.filter(x=>S.has(x)).length;if(t===0)K+=6;else if(t===1)K+=4;}for(let j=1;j<=K/2;j++)maxima[j]=Math.max(maxima[j],D.length);}
   for(let j=1;j<=h;j++){let L=h-j;assert((maxima[j]===L+1)===(caps[L]===2*j),"Vosper sharpness");capacityChecks++;}
  }
  if(p%12===7&&examples.length<10)examples.push({p,first,last,guaranteed:Math.floor(Math.sqrt((p-1)/3))});
 }
 return {primes,lengths,orbitCount,improved,nearImproved,sharpYes,sharpNo,directChecks,exhaustiveSets,capacityChecks,maxGain,best,examples};
}
console.log(JSON.stringify(audit(), null, 2));
