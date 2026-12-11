// Separate BigInt Cartesian replay and elementary trial division of all reported primes.
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b;
const conj=([a,b])=>[a,-b],gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const extend=(X,p)=>X.flatMap(z=>[mul(z,p),mul(z,conj(p))]);
const prime=p=>{if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true;};
function seed(){
 let X=[[1n,0n]];
 for(const p of [[3n,2n],[1n,4n],[5n,4n]])X=X.flatMap(z=>[mul(z,p),mul(z,mul(conj(p),conj(p))),mul(z,[norm(p),0n])]);
 return X;
}
function check(X,expected,period){
 const A=X.map(z=>mul([1n,2n],z)),B=A.map(([a,b])=>[-a,b]);
 if(new Set([...A,...B].map(String)).size!==2*X.length)throw Error("not disjoint");
 const D=new Set();let min=X.length,g=0n,R2=0n;
 for(const a of A){
  if(norm(a)>R2)R2=norm(a);
  const P=new Set();
  for(const b of B){
   const d=norm([a[0]-b[0],a[1]-b[1]]);
   if(d%4n!==0n)throw Error("normalization");P.add(d/4n);D.add(d/4n);
  }
  min=Math.min(min,P.size);
 }
 for(const d of D)g=gcd(g,d);
 if(D.size!==expected||g!==1n||R2>=period*period)throw Error("palette mismatch");
 return {n:X.length,K:D.size,minPin:min,gcd:String(g),subperiod:true};
}
function main(first,second){
 const X=seed(),P=5n*13n*17n*41n;let rows=[];
 for(const t of first.rows){
  const p=BigInt(t.p),z=[BigInt(t.a),BigInt(t.b)];
  if(!prime(p)||norm(z)!==p)throw Error("bad prime");
  const result=check(extend(X,z),t.K,P*p);
  if(result.minPin!==t.minPin)throw Error("pin mismatch");
  rows.push({primes:[t.p],...result});
 }
 for(const t of second){
  const f=first.rows.find(r=>r.p===t.first),p=BigInt(f.p),Y=extend(X,[BigInt(f.a),BigInt(f.b)]);
  for(const [K,q0,a,b,min,g] of t.known){
   const q=BigInt(q0),z=[BigInt(a),BigInt(b)];
   if(!prime(q)||norm(z)!==q||q===p)throw Error("bad prime");
   const result=check(extend(Y,z),K,P*p*q);
   if(result.minPin!==min||result.gcd!==String(g))throw Error("pin mismatch");
   rows.push({primes:[f.p,q0],...result});
  }
 }
 return {rows,totalEdges:rows.reduce((s,r)=>s+r.n*r.n,0)};
}

const fs=require("fs");
console.log(JSON.stringify(main(JSON.parse(fs.readFileSync("exceptional-results.json","utf8")),JSON.parse(fs.readFileSync("exceptional-second-results.json","utf8"))),null,2));
