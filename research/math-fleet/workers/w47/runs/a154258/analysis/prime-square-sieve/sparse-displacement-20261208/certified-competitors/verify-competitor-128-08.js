"use strict";
const fs = require("node:fs");
const path = require("node:path");
const input = process.argv[2] || path.join(__dirname, "competitor-128-08.json");
const z = JSON.parse(fs.readFileSync(input, "utf8"));
const fail = message => { throw new Error(message); };
const check = (condition, message) => { if (!condition) fail(message); };
const mod = (a,n) => (a % n + n) % n;
const gcd = (a,b) => { while (b) [a,b] = [b,a%b]; return a < 0n ? -a : a; };
const pow = (a,e,n) => { let r=1n; a=mod(a,n); while(e){ if(e&1n) r=r*a%n; a=a*a%n; e>>=1n; } return r; };
const inverse = (a,n) => {
  let [t,nt,r,nr]=[0n,1n,n,mod(a,n)];
  while(nr){ const q=r/nr; [t,nt]=[nt,t-q*nt]; [r,nr]=[nr,r-q*nr]; }
  check(r===1n,"nonunit affine denominator");
  return mod(t,n);
};
function add(P,Q,a,b,n) {
  if(P===null) return Q;
  if(Q===null) return P;
  const [x,y]=P,[u,v]=Q;
  if(x===u) {
    if(mod(y+v,n)===0n) return null;
    check(y===v,"mixed cases over a proper divisor");
  }
  const slope=x===u
    ? mod((3n*x*x+a)*inverse(2n*y,n),n)
    : mod((v-y)*inverse(u-x,n),n);
  const X=mod(slope*slope-x-u,n),Y=mod(slope*(x-X)-y,n);
  check(mod(Y*Y-X*X*X-a*X-b,n)===0n,"off-curve intermediate");
  return [X,Y];
}
function multiply(k,P,a,b,n) {
  let R=null,Q=P;
  while(k){ if(k&1n) R=add(R,Q,a,b,n); k>>=1n; if(k) Q=add(Q,Q,a,b,n); }
  return R;
}
const lucas=z.certificate.lucas, checkedLucas=new Set();
function verifyLucas(value) {
  const s=String(value);
  if(s==="2" || checkedLucas.has(s)) return;
  const n=BigInt(s), rows=lucas[s];
  check(rows && n < (1n<<64n),"missing or out-of-range Lucas node "+s);
  let product=1n;
  for(const [pv,e,av] of rows) {
    const ps=String(pv),p=BigInt(ps),a=BigInt(av);
    check(p>1n && p<n && e>0 && a>1n && a<n,"invalid Lucas row "+s);
    verifyLucas(ps);
    check(pow(a,n-1n,n)===1n,"Lucas Fermat witness failed "+s);
    check(gcd(pow(a,(n-1n)/p,n)-1n,n)===1n,"Lucas gcd witness failed "+s);
    product *= p**BigInt(e);
  }
  check(product===n-1n,"incomplete factorization of n-1 for "+s);
  checkedLucas.add(s);
}
function fib(k){ let a=0n,b=1n; for(let i=0;i<k;i++) [a,b]=[b,a+b]; return a; }
function main() {
  verifyLucas(z.certificate.leaf);
  let certified=BigInt(z.certificate.leaf);
  for(const L of z.certificate.links.slice().reverse()) {
    const n=BigInt(L.n),q=BigInt(L.q),a=BigInt(L.a),b=BigInt(L.b),x=BigInt(L.x),y=BigInt(L.y);
    check(q===certified && q<n,"broken elliptic descent chain");
    check(gcd(6n*(4n*a*a*a+27n*b*b),n)===1n,"singular curve modulo n");
    check(mod(y*y-x*x*x-a*x-b,n)===0n,"point is not on the curve");
    check(gcd(q,n)===1n,"order factor is not coprime to n");
    const u=q-1n;
    check(u*u>n && (u*u+n)**2n>4n*(u+2n)**2n*n,"strict Hasse separation failed");
    check(multiply(q,[x,y],a,b,n)===null,"claimed prime-order point does not vanish");
    certified=n;
  }
  const m=BigInt(z.prime_root),k=BigInt(z.proth.k),e=BigInt(z.proth.exponent),w=BigInt(z.proth.witness);
  check(m===1n+k*(1n<<e) && k>0n && k<(1n<<e) && (k&1n)===1n,"Proth shape failed");
  check(pow(w,(m-1n)/2n,m)===m-1n,"Proth witness failed");
  const r=BigInt(z.certificate.prime),D=BigInt(z.displacement);
  check(certified===r && r===m*m-D && D>BigInt(z.radius) && r>2n,"prime residual identity failed");
  check(z.addresses.length>0,"no original addresses");
  const addresses=z.addresses.map(v=>{
    const U=BigInt(v.u),fi=fib(v.i),fj=fib(v.j),fs=fib(v.s),ft=fib(v.t);
    check([v.i,v.j,v.s,v.t].every(n=>Number.isSafeInteger(n)&&n>=2),"invalid Fibonacci index");
    check(fi+fj*fj===U && Boolean((fi|fj)&1n),"original offset is not eligible");
    check(Boolean((fs|ft)&1n),"competing offset is not eligible");
    check(U<=BigInt(z.radius) && m*m+U<(m+1n)**2n,"original H2 bounds failed");
    check(m*m+U===r+fs+ft*ft,"prime representation identity failed");
    return {u:v.u,i:v.i,j:v.j,s:v.s,t:v.t};
  });
  return {
    verdict:"PASS",
    source_file:path.basename(input),
    radius:z.radius,
    prime_root_digits:m.toString().length,
    proth_exponent:Number(e),
    competitor_prime_digits:r.toString().length,
    elliptic_links:z.certificate.links.length,
    lucas_nodes:checkedLucas.size,
    checks:{
      complete_lucas_factorizations:true,
      curve_discriminants_and_points:true,
      prime_order_multiplications:true,
      strict_hasse_separation:true,
      proth_witness:true,
      original_and_competing_fibonacci_identities:true
    },
    displacement:D.toString(),
    addresses
  };
}
try { console.log(JSON.stringify(main())); }
catch(error) { console.error(error.stack || String(error)); process.exitCode=1; }
