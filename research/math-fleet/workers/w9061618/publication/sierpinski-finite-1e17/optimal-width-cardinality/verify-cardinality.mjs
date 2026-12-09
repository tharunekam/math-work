import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

function scan(lean, lo, hi) {
  const maskText=lean.match(/def masks : List \(ℕ × ℕ\) := \[([^\]]+)\]/)[1];
  const bankText=lean.match(/private def families : List \(ℕ × ℕ × ℕ\) :=\s*\[([\s\S]*?)\]/)[1];
  const masks=[...maskText.matchAll(/\((\d+),(\d+)\)/g)].map(([,qText,bitText])=>{
    const q=Number(qText), bits=BigInt(bitText);
    const residues=Array.from({length:q},(_,r)=>Number(bits>>BigInt((278460*r+1)%q)&1n));
    return {q,residues};
  });
  const bank=[...bankText.matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>{
    const [a,d,f]=m.slice(1).map(Number), modulus=5*a*d;
    if(!(a>0&&d>0&&f>0&&(5*a*a*d+1)%f===0&&Number.isSafeInteger(modulus*278460+f+1)))
      throw Error("bad or unrepresentable family");
    return {a,d,f,modulus};
  }).sort((a,b)=>a.f-b.f);
  if(masks.length!==25 || bank.length!==859)throw Error("source shape");
  // First five congruences form pairwise-coprime progression classes in k, p=278460k+1.
  let stride=1, classes=[0];
  for(const m of masks.slice(0,5)) {
    const next=[];
    for(const r of classes) for(let t=0;t<m.q;t++) {
      const n=r+t*stride;
      if(m.residues[n%m.q])next.push(n);
    }
    classes=next;stride*=m.q;
  }
  const mul=278460n;
  const kmin=Number((lo-1n)/mul), kmax=Number((hi-1n)/mul);
  if(!Number.isSafeInteger(kmax))throw Error("out of exact k range");
  const skip=Math.floor(kmin/stride), width=Math.floor(kmax/stride)-skip+2;
  const words=masks.slice(5).map(({q,residues})=>{
    const mask=(1n<<BigInt(width))-1n;
    const count=Math.ceil(width/q), repeat=((1n<<BigInt(count*q))-1n)/((1n<<BigInt(q))-1n);
    return {q,words:Array.from({length:q},(_,r)=>{
      let cycle=0n;
      for(let j=0;j<q;j++)if(residues[(r+(stride%q)*j)%q])cycle|=1n<<BigInt(j);
      return cycle*repeat&mask;
    })};
  });
  const rows=[];
  for(const residue of classes) {
    const base=residue+skip*stride;
    const top=Math.floor((kmax-base)/stride);
    if(top<0)continue;
    let b=(1n<<BigInt(top+1))-1n;
    for (const word of words){b&=word.words[base%word.q];if(!b)break}
    while(b) {
      const one=b&-b;
      b^=one;
      const j=one.toString(2).length-1;
      const k=base+j*stride;
      const p=mul*BigInt(k)+1n;
      if(p<=lo||p>hi)continue;
      const fam=bank.find(({modulus,f})=>(278460*(k%modulus)+1+f)%modulus===0);
      rows.push({p:String(p),fit:fam?[fam.a,fam.d,fam.f]:null});
    }
  }
  return rows.sort((a,b)=>BigInt(a.p)<BigInt(b.p)?-1:1);
}

function verifySharpCardinality(lean, certificate) {
  const points = scan(lean, 1n, 10n ** 17n).map(row => row.p);
  const pointSet = new Set(points);
  const floor = 10n ** 15n;
  if (points.length !== 136896 || points.filter(p => BigInt(p) > floor).length !== 135506)
    throw Error("registered masks differ");
  const checkedBank = certificate.bank.map(([a,d,f]) => {
    const m = 5*a*d;
    if (![a,d,f].every(v => Number.isSafeInteger(v) && v > 0) || m > 11845 || (5*a*a*d+1)%f)
      throw Error("invalid Type I triple");
    return {a,d,f,m};
  });
  if (new Set(checkedBank.map(t => [t.m,t.f%t.m].join(","))).size !== checkedBank.length)
    throw Error("repeated class");
  let maxWidth = 0;
  for (const t of checkedBank) maxWidth = Math.max(maxWidth, t.m);
  const counts = new Uint32Array(checkedBank.length);
  for (const point of points) {
    const p = BigInt(point), k = Number((p-1n)/278460n);
    const j = checkedBank.findIndex(({m,f}) => (278460*(k%m)+1+f)%m === 0);
    if (j < 0) throw Error("uncovered masked input "+point);
    counts[j]++;
    const t = checkedBank[j], a=BigInt(t.a), d=BigInt(t.d), f=BigInt(t.f);
    const v=(p+f)/(5n*a*d), e=(5n*a*a*d+1n)/f, h=v*e-a;
    const x=a*v*d, y=h*v*d, z=a*h*d*p;
    if (5n*a*d*v !== p+f || 5n*a*a*d+1n !== f*e ||
        !(0n<x && x<y && y<z && p<5n*x && 5n*x<=3n*p) ||
        5n*x*y*z !== p*(x*y+x*z+y*z) || x%a || x%v || v+p*a !== (5n*x-p)*h)
      throw Error("invalid ordered witness at "+point);
  }
  const list = certificate.dual.map(([point,weight]) => {
    if (!pointSet.has(point) || !Number.isSafeInteger(weight) || weight <= 0)
      throw Error("invalid weight");
    return {point, weight, k:Number((BigInt(point)-1n)/278460n), registered:BigInt(point)>floor};
  });
  if (new Set(list.map(row => row.point)).size !== list.length) throw Error("repeated dual point");
  const total=list.reduce((s,row)=>s+row.weight,0);
  const registeredTotal=list.reduce((s,row)=>s+(row.registered?row.weight:0),0);
  if (!Number.isSafeInteger(total) || total >= 2**32) throw Error("weight overflow");
  function divisors(n) {
    const small=[], large=[];
    for(let q=1; q*q<=n; q++) {
      if (n%q === 0) {
        small.push(q);
        if (q*q !== n) large.push(n/q);
      }
    }
    return small.concat(large.reverse());
  }
  let maxLoad=0, registeredMaxLoad=0;
  for (let w=1; w<=2369; w++) {
    const m=5*w;
    const load=new Uint32Array(m), registeredLoad=new Uint32Array(m);
    for (const row of list) {
      const r=(278460*(row.k%m)+1)%m;
      load[r]+=row.weight;
      if (row.registered) registeredLoad[r]+=row.weight;
    }
    for (const a of divisors(w)) {
      for (const f of divisors(5*a*w+1)) {
        const r=(m-f%m)%m;
        maxLoad=Math.max(maxLoad,load[r]);
        registeredMaxLoad=Math.max(registeredMaxLoad,registeredLoad[r]);
      }
    }
  }
  return {maximum_width:maxWidth, inputs:points.length, registered_inputs:135506,
    constructive_upper_bound:checkedBank.length, weighted_dual_points:list.length,
    weight_sum:total, max_weight_per_family:maxLoad, cardinal_lower_bound:Math.ceil(total/maxLoad),
    registered_weight_sum:registeredTotal, registered_max_weight_per_family:registeredMaxLoad,
    registered_cardinal_lower_bound:Math.ceil(registeredTotal/registeredMaxLoad)};
}

const source = readFileSync(process.argv[2]);
const blob = createHash("sha1").update("blob "+source.length+"\0").update(source).digest("hex");
if (blob !== "4ad8376080b3ef3fe8676209c38dd35a551238f7") throw Error("expected accepted Lean source");
const certificate = JSON.parse(readFileSync(process.argv[3],"utf8"));
console.log(JSON.stringify(verifySharpCardinality(source.toString("utf8"), certificate), null, 2));
