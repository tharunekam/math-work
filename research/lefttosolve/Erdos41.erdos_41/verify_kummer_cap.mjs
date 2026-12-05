// Nonlinear Kummer norm lifting over F_11, using exact quotient fields.
const P=11, r=7;
const mod=a=>(a%P+P)%P;
function need(b,m){if(!b)throw Error(m);}
function ring(f){
  const d=f.length-1,sparse=[];
  for(let k=0;k<d;k++)if(f[k])sparse.push([k,f[k]]);
  function elem(i,n=1){const z=Array(d).fill(0);z[i]=mod(n);return z;}
  const one=elem(0),x=elem(1);
  const add=(a,b)=>a.map((v,i)=>mod(v+b[i]));
  const sub=(a,b)=>a.map((v,i)=>mod(v-b[i]));
  const same=(a,b)=>a.every((v,i)=>v===b[i]);
  function mul(a,b){
    const c=Array(2*d-1).fill(0);
    for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]+=a[i]*b[j];
    for(let i=c.length-1;i>=d;i--){const z=mod(c[i]);for(const [k,v] of sparse)c[i-d+k]-=z*v;}
    return c.slice(0,d).map(mod);
  }
  function pow(a,n){let z=one;for(;n>0n;n>>=1n){if(n&1n)z=mul(z,a);a=mul(a,a);}return z;}
  return{d,elem,one,x,add,sub,same,mul,pow};
}
// A cubic with no root over F_11 is irreducible. Choose its root to be a non-seventh-power.
let cubic=null;
for(let a=0;a<P&&!cubic;a++)for(let b=1;b<P&&!cubic;b++){
  if(Array.from({length:P},(_,t)=>mod(t**3+a*t+b)).includes(0))continue;
  const k=ring([b,a,0,1]);
  if(!k.same(k.pow(k.x,190n),k.one))cubic=[b,a,0,1];
}
need(cubic,'old cubic');
const F=Array(22).fill(0);for(let i=0;i<=3;i++)F[7*i]=cubic[i];
const K=ring(F),Q=11n**7n,M=Q**3n-1n;
need(K.same(K.pow(K.x,11n**21n),K.x)&&!K.same(K.pow(K.x,Q),K.x),'cubic level');
const trace=K.add(K.x,K.add(K.pow(K.x,Q),K.pow(K.x,Q*Q)));
need(K.same(K.pow(trace,Q),trace)&&!K.same(K.pow(trace,11n),trace),'trace degree seven');
let shift=null,offset=null;
for(let b=0;b<P&&!shift;b++){
 const a=K.add(trace,K.elem(0,b));
 if(!K.same(K.pow(K.add(K.x,a),M/7n),K.one)){shift=a;offset=b;}
}
need(shift,'nontrivial good shift');
need(K.same(K.pow(shift,Q),shift)&&!K.same(K.pow(shift,11n),shift),'outside previous field');
let inv=1n;
while((inv*(Q-1n)+1n)%7n!==0n)inv++;
inv=(inv*(Q-1n)+1n)/7n;
const points=Array.from({length:P},(_,j)=>K.pow(K.sub(K.elem(0,j),shift),inv));
for(let j=0;j<P;j++)
 need(K.same(K.add(K.pow(points[j],7n),shift),K.elem(0,j)),'inverse');
let checked=0,matches=0;
for(let a=0;a<P;a++)for(let b=a+1;b<P;b++)for(let c=b+1;c<P;c++){
 const ratio=K.mul(K.sub(points[c],points[a]),K.pow(K.sub(points[b],points[a]),Q-2n));
 if(K.same(K.pow(ratio,11n),ratio))matches++;
 checked++;
}
need(checked===165&&matches===0,'collinear triple');
console.log(JSON.stringify({characteristic:11,kummer_degree:7,cubic_constant_to_leading:cubic,
 upper_field_order:String(11n**21n),intermediate_base_order:String(Q),
 shift:'Tr_(K/E)(X)+'+offset,nonseventh_power_radicand:true,
 seventh_power_inverse_exponent:String(inv),old_labels:11,
 distinct_unordered_triples_checked:checked,collinear_triples:matches},null,2));
