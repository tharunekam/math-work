const {rootFloor,gcdNumber}=require("./slope.cjs");
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}

function squareClassSweep(K,A,B,bound){
 const primes=primeList(439).filter(p=>p>3);
 const s=primes.map(p=>{const P=BigInt(p),AA=Number((A*A)%P),BB=Number((3n*B*B)%P);
  const powers=Array.from({length:p},(_,j)=>Number(BigInt(j)**18n%P));
  const squares=new Set(Array.from({length:p},(_,j)=>j*j%p));
  const good=powers.map((h,j)=>squares.has((AA*h-BB+p)%p)?j:-1).filter(x=>x>=0);
  return {p,good};
 }).filter(s=>s.good.length<s.p).sort((a,b)=>a.good.length/a.p-b.good.length/b.p);
 const out={M0:K,gamma_numerator:String(A),gamma_denominator:String(B),bounded_denominator:bound,positive_numerator_candidates:0,exact_square_checks:0,solutions:[]};
 for(let n=1;n<=bound;n++){
  const N=BigInt(n),J=B*N**9n,max=Number(rootFloor((1n+3n*J*J)/(2n*A),9));
  if(!Number.isSafeInteger(max))throw Error("use integer ranges");out.positive_numerator_candidates+=max;
  if(!max)continue;
  const tests=s.filter(({p})=>n%p!==0).map(({p,good})=>{const valid=new Uint8Array(p),res=good.map(r=>((n%p)*r)%p);
    for(const v of res)valid[v]=1;return {p,res,valid};});
  let step=1,first=[0],rest=[];
  for(const t of tests){
   if(step*t.p>Math.min(180000,max/8)){rest.push(t);continue;}
   let inv=1;while((step*inv)%t.p!==1)inv++;const next=[];
   for(const x of first)for(const v of t.res)next.push(x+step*((((v-x)%t.p+t.p)%t.p*inv)%t.p));
   first=next;step*=t.p;
  }
  for(const r of first)for(let m=r||step;m<=max;m+=step){
   if(rest.some(t=>!t.valid[m%t.p])||gcdNumber(m,n)!==1)continue;out.exact_square_checks++;
   const U=A*BigInt(m)**9n,rad=U*U-3n*J*J;if(rad<0n)continue;
   const V=rootFloor(rad,2);if(V*V===rad)out.solutions.push([n,m,String(V),String(J)]);
  }
 }
 return out;
}
const classes=[{"m":"5208","c":"58375353","A":"677871849430349497757922996353315091993","B":"868","mMaxN1":"0"},{"m":"342","c":"222235993","A":"1084181482799253117103784582095901326326386","B":"57","mMaxN1":"0"},{"m":"33779870936","c":"1","A":"9","B":"16889935468","mMaxN1":"153"}];
console.log(JSON.stringify({classes,runs:classes.map(k=>squareClassSweep(k.m,BigInt(k.A),BigInt(k.B),512))},null,2));
