import {readFileSync} from 'node:fs';

function verifyFixed(forms,certificate,remaining) {
 const assert=(ok,message)=>{if(!ok)throw Error(message)};
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const primes=new Set();
 function isPrime(s){
   if(primes.has(s))return;
   const n=Number(s);assert(Number.isSafeInteger(n)&&String(n)===String(s)&&n>=2,'invalid prime');
   if(n!==2)assert(n%2===1,'even factor');
   for(let i=3;i*i<=n;i+=2)assert(n%i!==0,'composite factor');
   primes.add(s);
 }
 function checkIdentity(F,G,which){
   const coef=which.multipliers.map(BigInt),c=BigInt(which.constant);
   assert(c>0n&&coef.length===8,'bad identity dimensions');
   for(let i=0;i<8;i++){
     let v=0n;
     for(let k=0;k<8;k++){
       const d=i-k%4;
       if(d>=0&&d<5)v+=coef[k]*(k<4?F[d]:G[d]);
     }
     assert(v===(i===0?c:0n),'incorrect Bezout polynomial identity');
   }
   return c;
 }
 function excludes(F,h,prime){
   const p=BigInt(prime),mod=(n,m)=>(n%m+m)%m;
   function ord(x){if(x===0n)return Infinity;let v=0;while(x%p===0n){v++;x/=p;}return v;}
   const e=ord(h),unit=h/(p**BigInt(e)),unitDepth=p===2n?4:1;
   const residues=Array.from({length:unitDepth+1},(_,i)=>{
     const m=p**BigInt(i),s=new Set();
     // At 2 all fourth powers of odd integers are 1 mod 16; at odd p
     // these enumerations concern the first residue field only.
     if(p===2n)s.add(mod(unit,m));
     else if(i===0)s.add(0n);
     else for(let v=1n;v<p;v++)s.add(mod(unit*v**4n,m));
     return s;
   });
   let disks=0;
   function visit(f,x,k){
     disks++;
     const [a,b,c,d,f0]=f;
     const value=(((a*x+b)*x+c)*x+d)*x+f0;
     const prec=Math.min(ord(((4n*a*x+3n*b)*x+2n*c)*x+d)+k,
       ord((6n*a*x+3n*b)*x+c)+2*k,ord(4n*a*x+b)+3*k,ord(a)+4*k);
     const common=Math.min(prec,e);
     if(value%p**BigInt(common)!==0n)return true;
     if(prec>e){
       const extra=Math.min(unitDepth,prec-e),m=p**BigInt(extra);
       if(!residues[extra].has(mod(value/(p**BigInt(e)),m)))return true;
       if(extra===unitDepth)return false;
     }
     assert(k<24,'proof requires greater fixed precision');
     const step=p**BigInt(k);
     for(let digit=0n;digit<p;digit++)if(!visit(f,x+digit*step,k+1))return false;
     return true;
   }
   for(let x=0n;x<p;x++)assert(visit(F,x,1),'first chart contains surviving disk');
   assert(visit([...F].reverse(),0n,1),'second chart contains surviving disk');
   return disks;
 }
 const entries=[],seen=new Set(),lookup=new Map(forms.map(r=>[r.j+'/'+r.id,r]));
 for(const c of certificate){
   const key=c.j+'/'+c.id,r=lookup.get(key);
   assert(r&&!seen.has(key),'missing or duplicated covering');seen.add(key);
   const F=r.F.map(BigInt),G=r.G.map(BigInt);
   const a=checkIdentity(F,G,c.identities[0]);
   const b=checkIdentity([...F].reverse(),[...G].reverse(),c.identities[1]);
   const D=a*b/gcd(a,b);assert(String(D)===c.D,'incorrect common denominator');
   const counts=new Map();let product=1n;
   for(const s of c.factors){isPrime(s);product*=BigInt(s);counts.set(s,(counts.get(s)||0)+1);}
   assert(product===D,'incomplete factorization');
   let divisors=[1n];
   for(const [p,e] of counts)divisors=divisors.flatMap(h=>Array.from({length:Math.floor(e/2)+1},(_,i)=>h*BigInt(p)**BigInt(2*i)));
   const local=new Map(c.local);assert(local.size===c.local.length,'duplicated local divisor');
   const retained=[],rejected=[];for(const h of divisors){
     const p=local.get(String(h));
     if(p===undefined){retained.push(String(h));continue;}
     isPrime(String(p));const disks=excludes(F,h,p);
     rejected.push([String(h),p,disks]);local.delete(String(h));
   }
   assert(local.size===0&&JSON.stringify(retained)===JSON.stringify(c.retained),'incomplete RHS coverage');
   entries.push({j:c.j,id:c.id,D:String(D),rejected:rejected.length,disks:rejected.reduce((n,r)=>n+r[2],0),retained});
 }
 assert(remaining.length===seen.size&&remaining.every(([j,i])=>seen.has(j+'/'+i)),'class coverage');
 return entries;
}

const file=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const report=verifyFixed(file('forms.json'),file('fixed-rhs.json'),file('local-classes.json').survivingClasses);
console.log(JSON.stringify(report,null,2));
