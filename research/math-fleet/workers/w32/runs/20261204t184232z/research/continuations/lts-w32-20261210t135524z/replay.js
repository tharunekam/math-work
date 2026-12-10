const fs=require('fs');
const out=(function replay(raw){
 const cases=JSON.parse(raw,(_,x)=>typeof x==="string"&&/^-?\d+$/.test(x)?BigInt(x):x);
 const mod=(x,p)=>(x%p+p)%p,abs=x=>x<0n?-x:x;
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return abs(a)}
 function pow(a,e,p){let z=1n;a=mod(a,p);while(e>0n){if(e%2n)z=z*a%p;a=a*a%p;e/=2n}return z}
 function isqrt(x){if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
 function split(p,i){let a=p,b=i;while(b*b>p){[a,b]=[b,a%b]}const c=isqrt(p-b*b);if(b*b+c*c!==p)throw Error("split");return [b,c]}
 const prime=p=>{for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return p>1n};
 const small=Array.from({length:300},(_,i)=>BigInt(i+2)).filter(prime);
 function proth(e){
  const T=1n<<BigInt(e);
  for(let k=1n;k<T&&k<30000n;k+=2n){
   let p=k*T+1n;if(small.some(d=>p%d===0n))continue;
   for(let a=2n;a<=7n;a++)if(pow(a,(p-1n)/2n,p)===p-1n)return {p,k,e,a,delta:split(p,pow(a,(p-1n)/4n,p))};
  }throw Error("no Proth");
 }
 const N=v=>v[0]*v[0]+v[1]*v[1];
 function assert(x,s){if(!x)throw Error(s)}
 let total=0,checks=0,witness=0;
 const results=[];
 for(const c of cases){
  const {ps,Q,r,M,io,words,L,b}=c;
  const t=2**b;
  for(let j=0;j<ps.length;j++)assert(prime(ps[j])&&mod(io[j]*io[j]+1n,ps[j])===0n,"prime root");
  let i=2n;while(mod(i*i+1n,r)!==0n)i++;const pr=split(r,i);
  const max=[c.fact,c.generic,c.control].flat().reduce((m,v)=>N(v)>m?N(v):m,0n);
  const cert=proth(Math.max(20,max.toString(2).length-2*M.toString(2).length+20));
  const {p:s,delta:[dx,dy]}=cert;
  assert(cert.k%2n===1n&&cert.k<(1n<<BigInt(cert.e))&&s===cert.k*(1n<<BigInt(cert.e))+1n&&pow(cert.a,(s-1n)/2n,s)===s-1n&&dx*dx+dy*dy===s,"Proth certificate");
  const q=M*s;
  function analyze(base,lift){
   // Direct coordinate construction, followed by expanded squared-distance formula.
   const A=base.flatMap(([x,y])=>lift?[[dx*(x+Q)-dy*y,dy*(x+Q)+dx*y],[dx*x-dy*y+M*pr[0],dy*x+dx*y+M*pr[1]]]:[[x+Q,y]]);
   const w=lift?words.flatMap(x=>[x,x]):words, size=A.length, labels=new Map(),categories=[new Set(),new Set(),new Set()];
   const key=v=>v[0]+":"+v[1],keys=new Set(A.map(key));
   assert(keys.size===size&&A.every(v=>!keys.has(key([-v[0],-v[1]]))),"balanced disjoint");
   let maxF=0,d=0n,X=0n,shared=0,pinCount=0,deficit=0;
   const wanted=lift?s*L:L,step=lift?2:1;
   for(let a=0;a<size;a++){
    let na=N(A[a]);if(na>X)X=na;
    let pin=new Map();
    if(lift){assert((na%r===0n)===(a%2===1),"r buffer");if(a%2===0)assert(na%s===0n,"s buffer")}
    for(let z=0;z<size;z++){
     const nb=N(A[z]),D=na+nb+2n*(A[a][0]*A[z][0]+A[a][1]*A[z][1]);
     assert(D>0n,"positive");total++;d=gcd(d,D);labels.set(D,(labels.get(D)||0)+1);pin.set(D,(pin.get(D)||0)+1);
     if(D===wanted)shared++;
     const cat=Number(Math.floor(a/step)%(t+1)!==0)+Number(Math.floor(z/step)%(t+1)!==0);
     categories[cat].add(D);
     for(let j=0;j<ps.length;j++){
      const p=ps[j],slot=j%4,block=Math.floor(j/4);
      // Norm is zero exactly when the two endpoints do not both omit this slot.
      assert((D%p!==0n)===(w[a][block]===slot&&w[z][block]===slot),"exact erasure");checks++;
     }
    }
    for(let f of pin.values())maxF=Math.max(maxF,f);deficit+=size-pin.size;if(pin.has(wanted))pinCount++;
   }
   return {n:size,K:labels.size,gcd:d,maxFiber:maxF,pinCount,shared,deficit,categoryK:categories.map(x=>x.size),X,subperiod:X<(lift?q:M)**2n};
  }
  const stats={};
  for(let name of ["fact","generic","control"]){
   stats[name]={base:analyze(c[name],false),lift:analyze(c[name],true)};
   assert(stats[name].base.K===c.stats[name].K&&stats[name].base.gcd===c.stats[name].gcd&&stats[name].base.shared===c.stats[name].sharedMultiplicity,"base replay");
   assert(stats[name].lift.subperiod,"subperiod");
   if(name!=="control"){
    assert(stats[name].lift.shared>=2*t*t&&stats[name].lift.maxFiber>=t,"lifted witness");
    for(let w of c.witness)for(let k of w.targets){
     const [x,y]=c[name][w.pin],[u,v]=c[name][k];
     assert(s*((x+u+2n*Q)**2n+(y+v)**2n)===s*L,"star witness");witness++;
    }
   }
  }
  results.push({b,cert,q,stats});
 }
 return {results,total,checks,witness};
})(fs.readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify(out,(_,v)=>typeof v==='bigint'?v.toString():v,2));
