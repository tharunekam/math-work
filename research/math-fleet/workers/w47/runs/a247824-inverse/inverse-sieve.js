function makeRank(limit) {
  const words = new Uint32Array(Math.ceil((Math.floor((limit-1)/2)+1)/32));
  const composite = k => (words[k>>>5] & (1<<(k&31)))!==0;
  words[0]=1;
  for(let p=3;p*p<=limit;p+=2) {
    if(composite((p-1)/2)) continue;
    for(let k=(p*p-1)/2;k<=(limit-1)/2;k+=p) words[k>>>5] |= 1<<(k&31);
  }
  function pop(x){
    x-= (x>>>1)&0x55555555;
    x=(x&0x33333333)+((x>>>2)&0x33333333);
    return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
  }
  const prior=new Uint32Array(Math.ceil(words.length/16)+1);
  for(let block=0;block<prior.length-1;block++){
    let n=prior[block];
    for(let w=block*16;w<Math.min(words.length,(block+1)*16);w++) n+=32-pop(words[w]);
    prior[block+1]=n;
  }
  function pi(x){
    if(!Number.isSafeInteger(x)||x>limit) throw Error("rank input outside certified sieve "+x);
    if(x<2)return 0;
    const k=Math.floor((x-1)/2),w=k>>>5,b=w>>>4;
    let count=1+prior[b];
    for(let j=b*16;j<w;j++) count+=32-pop(words[j]);
    return count+pop((~words[w])&(0xffffffff>>>(31-(k&31))));
  }
  function nth(n){
    if(n<1||n>pi(limit))throw Error("ordinal outside table");
    let lo=1,hi=limit;
    while(hi-lo>1){const mid=Math.floor((lo+hi)/2);if(pi(mid)>=n)hi=mid;else lo=mid;}
    if(pi(hi)!==n||pi(hi-1)!==n-1)throw Error("ordinal calibration failed");
    return hi;
  }
  return {pi,nth};
}
function inverseAudit(rank, slope, bound) {
 const {pi,nth}=rank, n=1322164, pn=20868473, cap=1748116320732;
 function forward(a){return Math.max(a,Math.min(cap,1+pi(slope*(a+n)-pn-1)));}
 function inverse(b){
   if(b>cap)return b;
   if(b<=1)return 0;
   return Math.min(b,Math.max(0,Math.floor((nth(b-1)+pn)/slope)+1-n));
 }
 const inverseFloors=[bound];
 while(inverseFloors.at(-1)>0){
    const before=inverseFloors.at(-1), after=inverse(before);
    if(after>0 && !(forward(after-1)<before))throw Error("smaller input also succeeds");
    if(!(forward(after)>=before))throw Error("first input fails");
    inverseFloors.push(after);
    if(after===before)break;
 }
 const forwardFromOne=[1];
 for(let i=1;i<=850;i++) {
    const prior=forwardFromOne.at(-1),next=forward(prior);
    forwardFromOne.push(next);
    if(next===prior)break;
 }
 const firstByForward=forwardFromOne.findIndex(a=>a>=bound);
 const firstByInverse=inverseFloors.findIndex(b=>b<=1);
 if(firstByInverse!==firstByForward)throw Error("duality failed");
 const firstOneFewer=inverseFloors[firstByInverse-1];
 const selective=[0,1,10,25,50,100,150,200,firstByInverse-2,firstByInverse-1,firstByInverse,850].map(budget=>({budget,minimumStart:inverseFloors[Math.min(budget,inverseFloors.length-1)]}));
 return {slope,bound,firstHitFromOne:firstByInverse,firstOneFewer,previousValue:forwardFromOne[firstByInverse-1],firstValue:forwardFromOne[firstByInverse],leastBudgetGuaranteeingAllStarts:inverseFloors.indexOf(0),fixedPoint:forwardFromOne.at(-1),firstFixedStep:forwardFromOne.length-2,selective,exactMinimumStartByBudget:inverseFloors};
}
const rank=makeRank(620000000);
if(rank.nth(1322164)!==20868473)throw Error('fixed prime does not match');
console.log(JSON.stringify([inverseAudit(rank,18,13035617),inverseAudit(rank,19,30841311)],null,2));
