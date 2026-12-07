const S = [];
for (let x = -5; x <= 5; x++) for (let y = -5; y <= 5; y++)
  if (x*x + y*y === 25) S.push([x,y]);
const dot = ([a,b],[x,y]) => a*x+b*y;
const cross = ([a,b],[x,y]) => a*y-b*x;
const half = ([x,y]) => y > 0 || (y === 0 && x > 0) ? 0 : 1;
const gcd = (a,b) => b ? gcd(b,a%b) : Math.abs(a);
const directions = new Map();
function boundary(x,y) {
  const g = gcd(Math.abs(x),Math.abs(y));
  if (g === 0) return;
  for (const sign of [-1,1]) {
    const v=[sign*x/g,sign*y/g];
    directions.set(v.join(','),v);
  }
}
for (const [x,y] of S) {
  boundary(-y,x);
  for (const [u,v] of S) boundary(v-y,x-u);
}
const sorted=[...directions.values()].sort((a,b) => half(a)-half(b) || -cross(a,b));
const realized=[];
for (let i=0;i<sorted.length;i++) {
  const u=sorted[i],v=sorted[(i+1)%sorted.length];
  if (cross(u,v) <= 0) throw new Error('angular gap');
  realized.push(u,[u[0]+v[0],u[1]+v[1]]);
}
const masks=S.map(y=>Array.from(new Set(realized.filter(q=>dot(q,y)>0).map(q=>
  S.reduce((m,x,i)=>m|(dot(q,x)<dot(q,y)?1<<i:0),0)))));
const pop=new Uint8Array(1<<S.length);
for(let i=1;i<pop.length;i++)pop[i]=pop[i>>1]+(i&1);
let cases=0, sharpCases=0; const maximum={};
for(let m=1;m<pop.length;m++) {
  const minMiss=masks.flatMap((v,i)=>(m&(1<<i))?[Math.min(...v.map(z=>pop[z&m]))]:[]);
  for(let t=0;t<=pop[m];t++) {
    const eligible=minMiss.filter(k=>k<=t).length;
    if (eligible>2*(t+1)) throw new Error('two-gap cap');
    if (eligible>3*t+2) throw new Error('reference arc cap');
    if (eligible===2*(t+1) && eligible<pop[m]) sharpCases++;
    maximum[t]=Math.max(maximum[t]||0,eligible);
    cases++;
  }
}
const record={integerCircle:S,baseDirections:sorted.length,normalsAndChambers:realized.length,
  nonemptySiteSets:pop.length-1,siteSetBudgets:cases,nontrivialSharpCases:sharpCases,maximumEligible:maximum};
console.log(JSON.stringify(record,null,2));
