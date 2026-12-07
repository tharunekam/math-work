// Independent replay by sieving each progression modulo 11*13*17*19 separately.
const D=[0,6,12,20,26,32,44,60,66,72,80,104,116];
const limit=2275353901, period=11*13*17*19, sieveBound=10000;
function isPrime(n) {
  if(n<2)return false;
  for(let d=2;d*d<=n;d++)if(n%d===0)return false;
  return true;
}
function inverse(a,p) {
  let u=a%p,v=p,x=1,y=0;
  while(v){const k=Math.floor(u/v);[u,v]=[v,u-v*k];[x,y]=[y,x-y*k];}
  if(u!==1)throw Error("noninvertible step");
  return (x%p+p)%p;
}
const filters=[];
for(let p=23;p<=sieveBound;p++)if(isPrime(p)) {
  filters.push({p,inv:inverse(210*period,p),ds:[...new Set(D.map(d=>d%p))]});
}
let small=0,sieved=0,progressions=0;
const residuals=[],solutions=[];
for(let k=0;167+210*k<=sieveBound;k++) {
  small++;
  if(D.every(d=>isPrime(167+210*k+d)))solutions.push(k);
}
for(let r=0;r<period;r++) {
  if([11,13,17,19].some(p=>D.some(d=>(167+210*r+d)%p===0)))continue;
  progressions++;
  const count=Math.floor((limit-r)/period)+1;
  const eliminated=new Uint8Array(count);
  for(const {p,inv,ds} of filters) {
    const b0=(167+210*r)%p;
    for(const d of ds) {
      let t=(p-(b0+d)%p)%p*inv%p;
      for(;t<count;t+=p)eliminated[t]=1;
    }
  }
  for(let t=0;t<count;t++) {
    const k=r+period*t,b=167+210*k;
    if(b<=sieveBound)continue;
    sieved++;
    if(eliminated[t])continue;
    residuals.push(k);
    if(D.every(d=>isPrime(b+d)))solutions.push(k);
  }
}
residuals.sort((a,b)=>a-b);solutions.sort((a,b)=>a-b);
if(solutions.length!==1 || solutions[0]!==limit)throw Error("unexpected solutions");
console.log(JSON.stringify({small,progressions,sieved,residuals,solutions}));
