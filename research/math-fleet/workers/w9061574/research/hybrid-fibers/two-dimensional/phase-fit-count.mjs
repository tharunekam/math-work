import { readFileSync } from 'node:fs';
import { primes } from './phase-fit-search.mjs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const original=read('./phase-fit-13967553600.json');
const packets=read('./phase-fit-packets.json');
const rows=primes(original.primeLimit);
for(let i=0;i<rows.length;i++)rows[i].phase=original.phases[i][1];
const period=BigInt(original.period), area=period*period;
const old=rows.filter(row=>original.half%row.e===0);
const fresh=rows.filter(row=>original.half%row.e!==0);
const plane=[0n,0n,1n,0n,1n];
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
const mod=(a,n)=>(a%n+n)%n;
function inverse(a,n){if(n===1n)return 0n;let b=n,x=0n,y=1n;a=mod(a,n);while(a){let q=b/a;[b,a]=[a,b%a];[x,y]=[y,x-q*y]}if(b!==1n)throw Error('nonunit');return mod(x,n)}
function fiber(row,phase=row.phase,n=row.e){return [BigInt(row.a)%BigInt(n),BigInt(row.b)%BigInt(n),BigInt(phase)%BigInt(n),BigInt(n)]}
function cut(L,[a,b,c,n]){
  if(!L)return null;
  const [x,y,A,C,B]=L;
  const alpha=a*A+b*C,beta=b*B,gamma=c-a*x-b*y,d=gcd(beta,n),t=gcd(alpha,d);
  if(gamma%t)return null;
  const step=d/t, width=n/d, u=mod((gamma/t)*inverse(alpha/t,step),step);
  const inv=inverse(beta/d,width),v=mod(((gamma-alpha*u)/d)*inv,width);
  const slope=mod((-alpha*step/d)*inv,width),nextB=B*width;
  return [x+A*u,mod(y+C*u+B*v,nextB),A*step,mod(C*step+B*slope,nextB),nextB];
}
function meet(L,event){for(const row of event){L=cut(L,row);if(!L)break}return L}
function volume(L){return L?area/(L[2]*L[4]):0n}
function escape(L,events){
  function recur(part,start){let n=volume(part);for(let j=start;j<events.length;j++){
    const next=meet(part,events[j]);if(next)n-=recur(next,j+1);
  }return n}
  return L?recur(L,0):0n;
}
function format(n,d){const g=gcd(n,d);return (n/g)+'/'+(d/g)}
function freshCount(){
  const missed=[];
  for(const [u,v,all]of [[0,0,false],[1,0,false],[0,1,false],[1,1,false],[0,0,true]]){
    const events=fresh.map(r=>[fiber(r,r.phase,all||(r.a*u+r.b*v)%2?r.e/2:r.e)]);
    missed.push(escape(plane,events));
  }
  const n=area-4n*missed[0]+2n*(missed[1]+missed[2]+missed[3])-3n*missed[4];
  if(n%4n)throw Error('not invariant on four lifts');
  return {entireCoarseCells:String(n/4n),density:format(n,area)};
}
function provenGain(support){
  const grid=[[1n,0n,0n,7n],[0n,1n,0n,7n]];
  const prefix=[grid,...old.slice(0,support).map(r=>[fiber(r)])];
  const tail=old.slice(support).map(r=>[fiber(r)]);
  const cosets=packets.packets.map(v=>{
    const a=fresh.find(r=>r.p===v.p1), b=fresh.find(r=>r.p===v.p2);
    return [0,1].map(i=>[fiber(a,a.phase+i*a.e/2),fiber(b,b.phase+(1-i)*b.e/2)]);
  });
  const lattices=cosets.map(c=>c.map(event=>meet(plane,event)));
  const lower=lattices.map(locations=>{
    let total=0n;
    for(const C of locations){
      total+=escape(C,prefix);
      for(const ev of tail)total-=escape(meet(C,ev),prefix);
    }
    return total>0n?total:0n;
  });
  let intersections=0n;
  for(let i=0;i<cosets.length;i++)if(lower[i]>0n)for(let j=0;j<i;j++)if(lower[j]>0n){
    for(const C of lattices[i])for(const branch of cosets[j])
      intersections+=escape(meet(C,branch),prefix);
  }
  const n=lower.reduce((a,b)=>a+b,0n)-intersections;
  return {support,pairedOverlap:String(intersections),newCoarseCellLower:String((n+3n)/4n),
          density:format(n,area),eachFineLower:lower.map(String)};
}
const support=process.argv[2]===undefined?36:Number(process.argv[2]);
if(!Number.isInteger(support)||support<0||support>old.length)throw Error('support range');
const originalFresh=freshCount();
for(const [p,c] of packets.changes)fresh.find(r=>r.p===p).phase=c;
const fittedFresh=freshCount(),gain=provenGain(support);
if(originalFresh.entireCoarseCells!=='3856235576808048'||fittedFresh.entireCoarseCells!=='5049405891946788')throw Error('fresh result');
if(support===55&&gain.newCoarseCellLower!=='1080436630612932')throw Error('gain result');
console.log(JSON.stringify({period:original.period,originalFresh,fittedFresh,gain},null,2));
