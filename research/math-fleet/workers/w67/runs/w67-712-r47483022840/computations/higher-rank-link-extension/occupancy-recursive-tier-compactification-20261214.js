// Exact BigInt rational replay: tier-limit rank-five omitted quadruples.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
class F{constructor(n,d=1n){n=BigInt(n);d=BigInt(d);let g=gcd(n,d);this.n=n/g;this.d=d/g}add(b){return new F(this.n*b.d+b.n*this.d,this.d*b.d)}sub(b){return this.add(b.mul(-1))}mul(k){return new F(this.n*BigInt(k),this.d)}div(k){return new F(this.n,this.d*BigInt(k))}floor50(){return this.n*10n**50n/this.d}str(){return this.n+'/'+this.d}}
const I=(w,es)=>{w=BigInt(w);let p=new Map([[0n,1n]]);for(let e of es){e=BigInt(e);for(const [v,c] of [...p])p.set(v+e,(p.get(v+e)||0n)-c)}return [...p].reduce((s,[v,c])=>s.add(new F(c*w,w+v)),new F(0))};
const rep=(n,x)=>Array(n).fill(x);
const a=100000,b=301737,c=246479, hist=[12,107,4,2,1,0];
const g=hist.map((_,j)=>I(a,[3*c,...rep(3,a+2*b),...rep(5-j,3*a)]));
const f=Array(5).fill(new F(0));f[4]=new F(1);
for(let j=0;j<4;j++)f[j]=I(1,rep(4-j,5));
const h=I(b,[2*b,...rep(6,2*a+b)]), i=I(c,rep(6,a+2*c));
const star=hist.reduce((s,v,j)=>s.add(g[j].mul(2*v)),new F(101));
const density=star.mul(120).add(h.mul(7560)).add(i.mul(5040)).div(9**5-9);
const B=g[1].sub(g[0]),K=g[5].sub(g[0]).sub(B.mul(5)).div(10),A=f[4].sub(f[0]).div(4);
const max=(x,y)=>x.sub(y).n>=0n?x:y;
let n=0,worst=null,where=null;
for(let m=0;m<=126;m++)for(let U=Math.max(0,84-4*m);U<=84;U++){
 let D=4*m-84+U;
 if(U+D<12||D>5*(84-U)||(U===0&&m<25)||(m===25&&U===0))continue;
 let Q=Math.min(2*D,Math.floor(5*(3*(U+D)-36)/6));
 if(m===26&&U===0)Q=Math.min(Q,19);
 const loss=max(A.mul(6*U),f[4].sub(f[3]).mul(6*U).sub(f[4].sub(f[3].mul(2)).add(f[2]).mul(U*(U-1)/2)));
 const upper=f[4].mul(126-m).sub(loss).add(g[0].mul(126).add(B.mul(5*m)).add(K.mul(D+Q)).mul(2));
 const gap=upper.sub(star);if(worst===null||gap.sub(worst).n>0n){worst=gap;where=[m,U]}n++;
 if(gap.n>=0n)throw Error('nonnegative gap '+m+','+U);
}
if(n!==4475)throw Error('state count');
if(density.floor50()<=53999156415959027681035026055510786371900040064973n)throw Error('not improved');
const result={rates:[a,b,c],density:density.str(),floor:density.floor50().toString(),comparisons:n,worst:worst.str(),where};
console.log(JSON.stringify(result));
