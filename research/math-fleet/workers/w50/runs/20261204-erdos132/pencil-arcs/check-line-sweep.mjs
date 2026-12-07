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

let cases=0, sweeps=0, tieRuns=0, testedFlips=0, eligibleFlips=0;
const generic=realized.filter(g=>S.every(x=>dot(g,x)!==0));
for(let m=1;m<pop.length;m++) {
  const indices=S.map((_,i)=>i).filter(i=>m&(1<<i));
  const tmin=indices.map(i=>Math.min(...masks[i].map(z=>pop[z&m])));
  const n=indices.length;
  for(let t=0;t<=n;t++) {
    cases++;
    const eligible=new Set(indices.filter((x,i)=>tmin[i]<=t));
    if(!eligible.size) continue;
    const g=generic.find(g=>indices.filter(i=>dot(g,S[i])<0).length<=t);
    if(!g) throw Error('generic normal');
    const h=[-g[1],g[0]], sign=i=>dot(g,S[i]);
    const cmp=(i,j)=>(dot(h,S[i])*sign(j)-dot(h,S[j])*sign(i))*Math.sign(sign(i)*sign(j));
    const k=t+1,clip=c=>Math.max(0,Math.min(n-2*k,c-k));
    for(const tie of [-1,1]){
      const order=[...indices].sort((i,j)=>cmp(i,j)||tie*(i-j));
      if(order.some((j,r)=>r>0&&cmp(order[r-1],j)===0))tieRuns++;
      let count=indices.filter(i=>sign(i)<0).length;
      const init=count;let gains=0;
      for(const i of order) {
        const next=count+Math.sign(sign(i));
        if(eligible.has(i)&&clip(next)!==clip(count)) throw Error('marked event moved middle potential');
        if(eligible.has(i)) eligibleFlips++;
        if(clip(next)>clip(count))gains++;
        testedFlips++;count=next;
      }
      if(count!==n-init || gains<Math.max(0,n-2*k) || eligible.size>2*k)throw Error('telescope');
      sweeps++;
    }
  }
}
console.log(JSON.stringify({cases,sweeps,tieRuns,testedFlips,eligibleFlips},null,2));