// Exhaustively audit the cubic rows from F_27 and F_243 with integer arithmetic.
function buildField(degree) {
  const size = 3 ** degree;
  const digits = Array.from({length: size}, (_,value) => {
    return Array.from({length: degree}, (_,i) => Math.floor(value / 3**i) % 3);
  });
  const encode = xs => xs.reduceRight((acc,d) => 3*acc + (d%3+3)%3, 0);
  const sum = (a,b) => encode(digits[a].map((v,i) => v+digits[b][i]));
  const neg = a => encode(digits[a].map(v => -v));
  // Certifying a cycle of all nonzero elements proves that the chosen quotient is a field.
  for (let constant=1; constant<size; constant++) {
    if (constant%3===0) continue;
    const coefficients=digits[constant];
    function multiply(a,b) {
      const out = Array(2*degree-1).fill(0);
      for (let i=0;i<degree;i++) for(let j=0;j<degree;j++)
        out[i+j] += digits[a][i]*digits[b][j];
      for(let i=out.length-1;i>=degree;i--)
        for(let j=0;j<degree;j++) out[i-degree+j] -= out[i]*coefficients[j];
      return encode(out.slice(0,degree));
    }
    for(let generator=3;generator<size;generator++) {
      const powers=[], logs=Array(size).fill(-1);
      let x=1;
      while(x && logs[x]===-1) {
        logs[x]=powers.length;
        powers.push(x);
        x=multiply(x,generator);
      }
      if(x!==1 || powers.length!==size-1) continue;
      const prod=(a,b) => a&&b ? powers[(logs[a]+logs[b])%(size-1)] : 0;
      const div=(a,b) => !b ? null : a ? powers[(logs[a]-logs[b]+size-1)%(size-1)] : 0;
      return {size, degree, constant,generator,logs,powers,sum,neg,prod,div};
    }
  }
  throw new Error("no verified field model");
}
function ensure(value, label) {if(!value) throw new Error(label);}
function transpositions(field) {
  const {sum,neg,prod,div}=field;
  const poles=[0,1,2,null], maps=new Map();
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++) {
    const coeff=[a,b,c,d];
    if(coeff.find(Boolean)!==1 || !sum(prod(a,d),neg(prod(b,c)))) continue;
    const action=t => t===null ? div(a,c) : div(sum(prod(a,t),b),sum(prod(c,t),d));
    const perm=poles.map(t=>poles.indexOf(action(t)));
    const changed=perm.map((v,i)=>v===i?-1:i).filter(i=>i>=0);
    if(changed.length===2) maps.set(changed.join(","),{changed,action});
  }
  ensure(maps.size===6,"six transpositions");
  return Array.from(maps.values());
}
function check(degree) {
  const f=buildField(degree), Q=f.size, q=Q-1, B=32*q;
  const coeff=[B*B+1,2*B*B+B,4*B*B];
  coeff.push(-coeff.reduce((a,b)=>a+b,0));
  const par=Array.from({length:Q-3},(_,i)=>i+3);
  const site=t=>coeff[0]*f.logs[t]+coeff[1]*f.logs[f.sum(t,2)]+coeff[2]*f.logs[f.sum(t,1)];
  const row=par.map(site), n=row.length, triples=n*(n+1)*(n+2)/6;
  const data=new Float64Array(triples); let position=0;
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++)
    data[position++]=row[i]+row[j]+row[k];
  ensure(data.every(Number.isSafeInteger),"exact 53-bit integer labels");
  data.sort();
  for(let i=1;i<data.length;i++)ensure(data[i-1]!==data[i],"ordinary B3 collision");
  const actions=transpositions(f), palettes=[], residueSizes=[], strides=[];
  for(const {changed,action} of actions) {
    const [i,j]=changed, stride=Math.abs(coeff[i]-coeff[j]);
    const gaps=new Set(par.map(t=>site(action(t))-site(t)));
    ensure(gaps.size===n && !gaps.has(0),"distinct directed matching labels");
    for(const t of par) {
      ensure(action(action(t))===t && action(t)!==t,"fixed-point-free involution");
      const adjacent=par.filter(u=>gaps.has(site(u)-site(t)));
      ensure(adjacent.length===1&&adjacent[0]===action(t),"induced graph equals matching");
    }
    let residues=new Set(Array.from(gaps,d=>(d%stride+stride)%stride));
    ensure(residues.size <= 5**4,"bounded residue list");
    residueSizes.push(residues.size);palettes.push(gaps);strides.push(stride);
  }
  const components=new Set(par);let orbitCount=0;
  while(components.size) {
    const seed=components.values().next().value, seen=new Set([seed]);
    for(const t of seen) for(const {action} of actions) seen.add(action(t));
    ensure(seen.size===24,"regular S4 orbit");
    for(const t of seen)components.delete(t);
    orbitCount++;
  }
  let minMixed=n*n;
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++) {
    const mixed=new Set();
    for(const d of palettes[i]) {
      ensure(!palettes[j].has(d),"color matchings edge-disjoint");
      for(const e of palettes[j])mixed.add(d+e);
    }
    minMixed=Math.min(minMixed,mixed.size);
    const gcd=(a,b)=>b?gcd(b,a%b):a;
    ensure(Math.min(strides[i],strides[j])/gcd(strides[i],strides[j])>2*q,
      "finite reduced strides exceed all parameter differences");
  }
  return {Q,n,triples,orbitCount,residueSizes,minMixed,fullMixed:n*n,primitive:f.generator,modulus:f.constant};
}
const summary=[check(3),check(5)];
console.log(JSON.stringify(summary));
