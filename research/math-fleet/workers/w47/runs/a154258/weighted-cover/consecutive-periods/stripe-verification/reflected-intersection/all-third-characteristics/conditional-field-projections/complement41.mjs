// Run with Node from this directory. The 36 phase records are JSON lines.
import { readFileSync } from "node:fs";
const here=name=>process.argv[2]+'/'+name;
const old=JSON.parse(readFileSync(here("../doubled-prime-power-towers.json")));
const previous=JSON.parse(readFileSync(here("receipt.json")));
const fields=old.joint.find(row=>row.q===5).ps;
const Q=125, sites=Q*Q, phases=6;
if(fields[0]!=="5" || fields[1]!=="11" || fields.length!==20) throw Error("unexpected catalogue");
// Never parse the large integer receipts into JavaScript Numbers for the inequality.
const scale=1n<<72n, uniform=945152969694934163780n;
if(previous.max_conditional_625!==42 || uniform*5n<=scale) throw Error("wrong prior");
const ceil=(x,y)=>(x+y-1n)/y;
function phase(h,g) {
  const maps=[], counts=[], smallMaps=[];
  for(const field of fields) {
    const p=BigInt(field),f=[0n,1n],values=new Map(),ids=new Uint16Array(sites);
    for(let k=2;k<12*Q;k++) f.push((f[k-2]+f[k-1])%p);
    const ys=Array.from({length:Q},(_,j)=>f[2*g+12*j]**2n%p);
    for(let i=0;i<Q;i++) for(let j=0;j<Q;j++) {
      const x=(f[2*h+12*i]+ys[j])%p;
      if(!values.has(x)) values.set(x,values.size);
      ids[i*Q+j]=values.get(x);
    }
    maps.push(ids);counts.push(new Uint16Array(values.size));
    if(smallMaps.length<2) smallMaps.push(values);
  }
  const fib=[0,1];while(fib.length<140)fib.push((fib.at(-1)+fib.at(-2))%41);
  let holes=0;for(let i=0;i<10;i+=2)for(let j=0;j<10;j+=2)if((fib[2*h+12*i]+fib[2*g+12*j]**2)%41===24)holes|=1<<(5*(i%5)+(j%5));
  const all=Uint16Array.from({length:sites},(_,i)=>i).filter(z=>!(holes&(1<<(5*(Math.floor(z/Q)%5)+z%5))));
  const low=[],visits=[],r=[];
  for(const residue of [34]) {
    const id5=smallMaps[0].get(BigInt(residue%5)),id11=smallMaps[1].get(BigInt(residue%11));
    let best=sites,nodes=0;
    function visit(index,live) {
      nodes++;
      const caps=[];
      for(let f=index;f<fields.length;f++) {
        let peak=0;const count=counts[f];count.fill(0);
        for(const site of live) peak=Math.max(peak,++count[maps[f][site]]);
        caps.push(peak);
      }
      const bound=caps.reduce((x,y)=>x+y,0);
      if(live.length-bound>=best) return;
      if(index===6) {best=live.length-bound;return;}
      const tail=bound-caps[0],choices=[];
      counts[index].forEach((hits,id)=>{
        if(hits>0 && live.length-hits-tail<best) choices.push([hits,id]);
      });
      choices.sort((a,b)=>b[0]-a[0]);
      for(const [hits,id] of choices) {
        if(live.length-hits-tail>=best) break;
        visit(index+1,live.filter(site=>maps[index][site]!==id));
      }
    }
    visit(2,all.filter(site=>maps[0][site]!==id5 && maps[1][site]!==id11));
    const fiveMass=uniform*15625n+BigInt(best-5286)*scale;
    r.push(Number(ceil(25n*fiveMass,15625n*scale)));
    low.push(best);visits.push(nodes);
  }
  return {h,g,r,low,visits};
}
for(const h of [1,5])for(const g of [1,5])console.log(JSON.stringify(phase(h,g)));
