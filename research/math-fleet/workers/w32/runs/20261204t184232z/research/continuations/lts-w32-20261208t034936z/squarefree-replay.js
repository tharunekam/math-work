// Run with node squarefree-replay.js squarefree-scale-experiment.json
const d=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify((function replay(data){
const gcd=(x,y)=>{while(y){[x,y]=[y,x%y]}return x};
const out=[];
for(const c of data){
const pAll=c.blocks.flat(),q=pAll.reduce((a,p)=>a*BigInt(p),1n);
const options=c.blocks.map(B=>B.flatMap(p=>{let y=2;while(!Number.isInteger(Math.sqrt(p-y*y)))y+=2;let x=Math.sqrt(p-y*y);return [{p:BigInt(p),x:BigInt(x),y:BigInt(y)},{p:BigInt(p),x:BigInt(x),y:-BigInt(y)}]}));
let words=[[]];for(const opts of options)words=words.flatMap(w=>opts.map(o=>[...w,o]));
const pts=words.map(w=>{let D=w.reduce((s,o)=>s*o.p,1n),x=q/D,y=0n;for(const f of w){let t=x*f.x-y*f.y;y=x*f.y+y*f.x;x=t}return {x,y,N:q*q/D,S:w.map(o=>o.p)}});
for(const expected of c.perScale){
let u=BigInt(expected.u),P=new Set(),G=0n,badEdges=0,erasures=0,minGood=c.n,maxGood=0,minPin=c.n;
for(const a of pts){let good=0,pin=new Set();for(const b of pts){
let d=u*u*a.N+b.N-2n*u*(-a.x*b.y+a.y*b.x);
P.add(d);pin.add(d);G=gcd(G,d);
let bad=0;for(let j=0;j<a.S.length;j++)if(a.S[j]!==b.S[j]&&d%(b.S[j]*b.S[j])===0n)bad++;
if(bad){badEdges++;erasures+=bad}else good++;
}minGood=Math.min(minGood,good);maxGood=Math.max(maxGood,good);minPin=Math.min(minPin,pin.size)}
const got={u:expected.u,K:P.size,rawGcd:String(G),badEdges,erasures,minGood,maxGood,minPin};
if(JSON.stringify(got)!==JSON.stringify(expected))throw Error("replay mismatch "+JSON.stringify(got));
out.push({n:c.n,...got});
}
}
return out;
})(d),null,2));
