// Reproduce the finite progressions and verify every witness with integer arithmetic.
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
const read = name => JSON.parse(readFileSync(fileURLToPath(new URL(name, import.meta.url)), 'utf8'));
const input = read('./finite-cover-1e16.json');
const coupled = read('./paired-residue-polynomial-certificates.json');
const masks = input.prime_residue_masks.map(([q, mask]) => {
  const value = BigInt(mask);
  const residues = Array.from({length:q}, (_,i)=>i).filter(i=>(value>>BigInt(i)&1n)!==0n);
  return [q,residues,residues];
});
const polynomialAdd = (a,b) => Array.from({length:Math.max(a.length,b.length)}, (_,i)=>(a[i]??0n)+(b[i]??0n));
function polynomialMultiply(a,b) {
  const out = Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++) out[i+j]+=a[i]*b[j];
  return out;
}
for (const group of coupled.groups) {
  for (const c of group.certificates) {
    const p=[BigInt(c.first),BigInt(c.period)];
    const [x,y,z]=c.triple.map(coefficients=>coefficients.map(BigInt));
    const mul=polynomialMultiply, add=polynomialAdd;
    const left=mul(x,mul(y,z)).map(x=>5n*x);
    const right=mul(p,add(mul(y,z),add(mul(x,z),mul(x,y))));
    if(left.length!==right.length||left.some((u,i)=>u!==right[i])||[x,y,z].some(v=>v[0]<=0n))
      throw Error("invalid coupled polynomial");
    if(c.period!==278460*group.q*group.r||c.first%278460!==1||c.first%group.q!==c.mod_q||c.first%group.r!==c.mod_r)
      throw Error("invalid coupled class");
  }
}
function invMod(a,n){let x=0,y=1,c=n,d=a;while(d){const k=Math.floor(c/d);[c,d]=[d,c-k*d];[x,y]=[y,x-k*y]}return (x%n+n)%n}
function compile(entries,pairs){const stride=278460,sorted=[...entries].sort((x,y)=>x[2].length/x[0]-y[2].length/y[0]);
const specs=sorted.map(([q,b,a])=>{const image=new Uint8Array(q);for (const r of a)image[((r+q-1)*invMod(stride%q,q))%q]=1;return [q,image]});
const q0=[23,43,29,19,59];let wheel=[0],span=1;for(const q of q0){const [,im]=specs.find(k=>k[0]===q),A=Array.from({length:q},(_,i)=>i).filter(i=>im[i]),inverse=invMod(span%q,q),next=[];for(const old of wheel){for(const rem of A){const z=((rem-(old%q)+q)%q)*inverse%q;next.push(old+span*z)}}wheel=next;span*=q}
wheel.sort((a,b)=>a-b);const tail=specs.filter(([q])=>!q0.includes(q));const pn=pairs.map(o=>{const m=new Uint8Array(o.q*o.r);for(const c of o.certificates){let a=((c.mod_q+o.q-1)*invMod(stride%o.q,o.q))%o.q,b=((c.mod_r+o.r-1)*invMod(stride%o.r,o.r))%o.r;m[a*o.r+b]=1;}return [o.q,o.r,m]});return {stride,wheel,span,tail,pn}}
function screen(W,upper){const kmax=Number((upper-1n)/BigInt(W.stride)),plain=[],reduced=[];for(let b=0;b<=kmax;b+=W.span){for(const a of W.wheel){const k=b+a;if(k>kmax)break;let ok=true;for(const [q,im] of W.tail){if(!im[k%q]){ok=false;break}}if(!ok)continue;plain.push(k);for(const [q,r,m] of W.pn){if(m[(k%q)*r+(k%r)]){ok=false;break}}if(!ok)continue;let p193=(W.stride%193*(k%193)+1)%193,p199=(W.stride%199*(k%199)+1)%199;if(p193===189||p193===48||p199===190||p199===22)continue;reduced.push(k)}}return {plain,reduced,span:W.span,wheel:W.wheel.length,kmax}}

const computed=screen(compile(masks,coupled.groups),BigInt(input.bound));
if(computed.plain.length!==input.canonical_mask_survivors||computed.reduced.length!==input.certificates.length)
  throw Error("candidate count mismatch");
for(let i=0;i<input.certificates.length;i++) {
  const [k,kind,data]=input.certificates[i],p=278460n*BigInt(k)+1n;
  if(k!==computed.reduced[i])throw Error("missing or out-of-order candidate");
  if(kind==="unit"){if(p!==1n)throw Error("wrong unit");continue;}
  if(kind==="composite"){
    const f=BigInt(data);
    if(f<=1n||f>=p||p%f!==0n)throw Error("invalid proper factor");
    continue;
  }
  if(kind!=="prime")throw Error("unknown witness category");
  const [tag,a,b,f,e]=data.map(BigInt),m=5n*a*b;
  if((p+f)%m!==0n||(tag===1n?5n*a*a*b+1n:a+b)!==f*e)throw Error("invalid certificate constants");
  const c=(p+f)/m;
  let x,y,z;
  if(tag===1n){const h=c*e-a;x=a*h*b*p;y=a*c*b;z=h*c*b;}
  else if(tag===2n){x=a*b*c;y=a*e*c*p;z=b*e*c*p;}
  else throw Error("invalid certificate type");
  if(x<=0n||y<=0n||z<=0n||5n*x*y*z!==p*(x*y+x*z+y*z))throw Error("invalid Egyptian fraction");
}
console.log(JSON.stringify({bound:input.bound,single_mask_survivors:computed.plain.length,
  after_coupled_and_affine_cuts:computed.reduced.length,proper_factors:input.proper_factor,
  explicit_decompositions:input.positive_integer_triple,unit:input.unit}));
