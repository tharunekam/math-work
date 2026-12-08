// Finite rank-44 omitted-prime search. The first eight primes are forced by the
// threshold-616 theorem. The seventh odd row, 19, is assigned by CRT with the
// preceding odd primes. The compulsory eighth odd row, 23, branches explicitly.
const W = 307, omit = -1, slots = 36;
const forced = [3, 5, 7, 11, 13, 17, 19];
const period = forced.reduce((a,b)=>a*b,1);
function isPrime(n) {
  if (n<2) return false;
  for (let k=2;k*k<=n;k++) if(n%k===0) return false;
  return true;
}
const labels=[];
for (let p=3;p<W;p+=2) if(isPrime(p)&&p!==omit&&!forced.includes(p)) labels.push(p);
function mirror(a) { return (period-(a+W+1)%period)%period; }

function finiteLabelCounts(lo,hi) {
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||hi>period||lo>hi) throw Error('range');
  const units=new Uint8Array(hi-lo+W+1).fill(1);
  for(const p of forced) for(let j=(p-lo%p)%p;j<units.length;j+=p) units[j]=0;
  const cols=labels.map(p=>{const occ=new Uint8Array(p),freq=new Uint16Array(W+1);freq[0]=p;return {p,occ,freq,top:0};});
  const tops=new Uint16Array(W+1);tops[0]=labels.length;
  let stock=0;
  function update(n,delta) {
    if(!units[n-lo])return;
    stock+=delta;
    for(const c of cols){
      const i=n%c.p,old=c.occ[i],next=old+delta;
      c.occ[i]=next;--c.freq[old];++c.freq[next];
      const t=c.top;
      if(next>t){--tops[t];++tops[next];c.top=next;}
      else if(!c.freq[t]){--tops[t];++tops[t-1];c.top=t-1;}
    }
  }
  for(let x=lo+1;x<=lo+W;x++)update(x,1);
  const counts=Array(slots+2).fill(0), first=Array(slots+2).fill(-1);let representatives=0;
  for(let a=lo;a<hi;a++){
    if(a<=mirror(a)){
      representatives++;
      const t23=cols[0].top; if(cols[0].p!==23)throw Error('ordering');--tops[t23];
      let missing=stock-slots-(t23-1), n=1;
      for(let t=Math.ceil(W/29); t>=2&&missing>0;t--){const take=Math.min(slots-n,tops[t],Math.ceil(missing/(t-1)));missing-=take*(t-1);n+=take;}
      ++tops[t23];if(missing>0)n=slots+1;counts[n]++;if(first[n]<0)first[n]=a;
    }
    update(a+1,-1);update(a+W+1,1);
  }
  return {representatives,counts,first};
}


for(const [lo,hi] of [[0,2424769],[4849538,4849692]]) console.log(JSON.stringify(finiteLabelCounts(lo,hi)));
