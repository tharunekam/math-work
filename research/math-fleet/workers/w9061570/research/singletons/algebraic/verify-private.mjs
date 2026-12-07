import { readFileSync } from "node:fs";
const families = readFileSync(new URL("../../all-families-100m.csv", import.meta.url), "utf8").trim().split(/\r?\n/).slice(1).map(line => line.split(",").map(Number));
const expected = JSON.parse(readFileSync(new URL("./private-progression.json", import.meta.url), "utf8"));
function verifyPrivateAtlas(families, cert) {
  const familyCount=families.length, ord=new Map(families.map((r,i)=>[r[0],i]));
  const T=BigInt(cert.start),H=BigInt(cert.period);
  if(T<2n||H<=T||T%2n||H%2n||cert.witnesses.length!==4*familyCount)throw Error("bad parameter range");
  const prime = n => {for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>=2;};
  const phi=n=>{let k=n;for(let d=2;d*d<=n;d++)if(n%d===0){while(n%d===0)n/=d;k-=k/d;}if(n>1)k-=k/n;return k;};
  function pow(a,b,m){let y=1n;for(const digit of b.toString(2)){y=y*y%m;if(digit==="1")y=y*a%m;}return y;}
  const totients=families.map(x=>phi(x[0]-10));
  const occurrence=Array(familyCount).fill(0),seen=new Set();
  let exact=0,cross=0,max=0;
  for(const [F,p,s]of cert.witnesses){
    const k=ord.get(F),q=(p-1)/2,mod=BigInt(p),ordp=BigInt(p-1);
    if(k===undefined||seen.has(p)||!prime(p)||!prime(q)||H%ordp!==0n||Number((T/2n)%BigInt(q))!==s)throw Error("invalid or duplicated private prime");
    seen.add(p);occurrence[k]++;max=Math.max(max,p);
    const phase=Number(T%ordp), decimals=[10];
    for(let i=1;2**i<p;i++)decimals.push(decimals[i-1]*decimals[i-1]%p);
    for(let i=0;i<familyCount;i++){
      const [B,C,l,h]=families[i];
      if((B-10)%p===0)throw Error("prime is not a denominator unit");
      let e=((l+1)%(p-1)+(h%(p-1))*phase)%(p-1),z=C%p;
      for(let j=0;e;j++,e=Math.floor(e/2))if(e%2)z=z*decimals[j]%p;
      if((z+1)%p===0 ? i!==k : i===k)throw Error("private divisibility differs");
      cross++;
    }
    const [,C,l,h]=families[k],D=BigInt(F-10),m=D*mod,phiM=BigInt(totients[k])*ordp;
    for(const t of [T,T+H]){
      const e=(BigInt(l)+BigInt(h)*(t%phiM))%phiM;
      if((10n*BigInt(C)*pow(10n,e,m)+1n)%m!==0n)throw Error("original quotient failed at a concrete parameter");
      exact++;
    }
  }
  if(occurrence.some(k=>k!==4))throw Error("incomplete family");
  return {families:familyCount,private_primes:seen.size,distinct_per_family:4,maximum_prime:max,full_modulus_checks:exact,phase_comparisons:cross,progression_digits:H.toString().length,first_parameter_digits:T.toString().length};
}
const report = verifyPrivateAtlas(families, expected);
function reject(label, mutate) {
  const clone = JSON.parse(JSON.stringify(expected));
  mutate(clone);
  try { verifyPrivateAtlas(families, clone); } catch { return; }
  throw Error("negative control accepted: " + label);
}
reject("wrong first parameter", data => { data.start = (BigInt(data.start)+2n).toString(); });
reject("wrong period", data => { data.period = (BigInt(data.period)+2n).toString(); });
reject("duplicate prime", data => { data.witnesses[1] = data.witnesses[0]; });
reject("wrong cofactor", data => { data.witnesses[0][0] = data.witnesses[1][0]; });
reject("missing row", data => { data.witnesses.pop(); });
console.log(JSON.stringify(report));
