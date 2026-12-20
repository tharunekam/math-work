"use strict";
function primesThrough(maximum) {
  const composite=new Uint8Array(maximum+1), out=[];
  for(let p=2;p<=maximum;p++) {
    if(composite[p])continue;
    out.push(p);
    for(let k=p*p;k<=maximum;k+=p)composite[k]=1;
  }
  return out;
}
function mod(n,p){return ((n%p)+p)%p;}
function certify(v,target){
  const p=primesThrough(2*v.last_prime), k=v.prime_count, gap=v.gap, freedom=target-gap;
  if(p[k-1]!==v.last_prime||freedom<=0||freedom>=p[k])throw Error("wrong flank regime");
  const length=gap+2*freedom+1, mark=new Uint16Array(length);
  for(let i=0;i<k;i++)for(let n=mod(v.residues[i]+freedom,p[i]);n<length;n+=p[i])mark[n]++;
  for(let n=0;n<=gap;n++)if(!!mark[n+freedom] !== (n>0&&n<gap))throw Error("old covering certificate");
  let minimum=Infinity, left=0, winners=0;
  let stock=0;for(let n=1;n<target;n++)if(!mark[n])stock++;
  for(let shift=0;shift<=freedom;shift++){
    if(stock<minimum){minimum=stock;left=shift-freedom;winners=1;}
    else if(stock===minimum)winners++;
    if(shift<freedom)stock+=(mark[shift+target]===0)-(mark[shift+1]===0);
  }
  const q=p[k+minimum-1], first=p[k];
  if(!(6*q<gap && 8*first>=target))throw Error("multiple-of-prime separation fails");
  const residues=v.residues.slice();for(let n=left+1;n<left+target;n++)if(!mark[n+freedom])
    residues.push(mod(n,p[residues.length]));
  if(residues.length!==k+minimum)throw Error("sliding minimum mismatch");
  function hit(n){return residues.some((r,i)=>mod(n,p[i])===r);}
  let a=left,b=left+target;while(hit(a))a--;while(hit(b))b++;
  const out={prime_count:k+minimum,last_prime:q,gap:b-a,residues:residues.map((r,i)=>mod(r-a,p[i]))};
  let inc=0,single=0,mx=0;const counts=new Uint16Array(out.gap+1);
  for(let i=0;i<out.prime_count;i++)for(let n=out.residues[i];n<=out.gap;n+=p[i])counts[n]++;
  for(let n=0;n<=out.gap;n++){
    const c=counts[n];if((c===0)!==(n===0||n===out.gap))throw Error("final holes");
    inc+=c;single+=c===1;mx=Math.max(mx,c);
  }
  return {out,receipt:{originalCutoff:v.last_prime,originalGap:gap,target,minExtraRows:minimum,
    minCutoff:q,firstFreshPrime:first,checkedWindows:freedom+1,optimalWindows:winners,
    chosenLeft:left,finalLeft:a,finalRight:b,canonicalGap:b-a,covered:b-a-1,primeCount:out.prime_count,
    incidences:inc,singletonCovered:single,maximumMultiplicity:mx,
    proof:"Each flank is shorter than the first fresh prime. Cross-flank differences of survivors are even, at least the old gap and strictly below target. All multiples <=6q are below the old gap, and all multiples >=8q exceed the last relevant difference."}};
}
module.exports={certify};
