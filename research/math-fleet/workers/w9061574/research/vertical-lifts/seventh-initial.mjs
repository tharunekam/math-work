import { readFileSync } from 'node:fs';

function initialSeventh(baseline, rows) {
  function check(ok,reason) { if (!ok) throw Error(reason); }
  function mod(x,m) { return (x%m+m)%m; }
  function inverse(x,m) {
    let a=mod(x,m),b=m,u=1n,v=0n;
    while (b) { const q=a/b; [a,b]=[b,a%b]; [u,v]=[v,u-q*v]; }
    check(a===1n,"missing inverse"); return mod(u,m);
  }
  function power(x,e,m) {
    let y=1n;
    for (x=mod(x,m);e;e/=2n) { if (e%2n) y=y*x%m; x=x*x%m; }
    return y;
  }
  check(baseline.firstLayer==="1" && baseline.secondLayer==="2" && baseline.degree===7,
    "incorrect baseline");
  const H=BigInt(baseline.modulus)/6n;
  let n=BigInt(baseline.root)%H, Q=H, fresh=0;
  function prescribe(v,d) { n+=Q*mod((v-n)*inverse(Q,d),d); Q*=d; }
  prescribe(5n,6n);
  const T=27360, hit=new Uint8Array(T);
  for(const [kind,a,e,s] of rows) {
    check(Number.isSafeInteger(a) && Number.isSafeInteger(e) && a>=0 && a<e &&
      T%e===0,"bad residue");
    const d=BigInt(s), E=BigInt(e);
    check(d>1n && power(2n,E,d)===1n,"invalid 2-period");
    if(kind==="new") {
      prescribe(-inverse(power(2n,BigInt(a)*inverse(7n,E),d),d),d);
      fresh++;
    } else check(kind==="old" && (H%d===0n || d===3n),"unknown old modulus");
    check((power(n,7n,d)*power(2n,BigInt(a),d)+1n)%d===0n,"class fails");
    for(let j=a;j<T;j+=e) hit[j]=1;
  }
  check(hit.every(Boolean) && n%H===BigInt(baseline.root)%H && n%6n===5n &&
    n>H && rows.every(r=>n>BigInt(r[3])),"incomplete lift");
  return {degree:7,layers:[0,1,2],extraPeriod:T,extraClasses:rows.length,
    freshBlocks:fresh,root:String(n),modulus:String(Q)};
}

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
console.log(JSON.stringify(initialSeventh(read('./seventh-pair-receipt.json'),
  read('./seventh-initial-classes.json')),null,2));
