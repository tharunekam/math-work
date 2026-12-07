export function checkLargestPrime(q, e, split, inverseMethod = "euclid") {
  const all = [];
  for (let p=2;p<=q;p++) {
    let prime=true;for(let d=2;d*d<=p;d++)if(p%d===0){prime=false;break;}
    if(prime)all.push(p);
  }
  if(q<=5 || all.at(-1)!==q || e<1 || !Number.isInteger(e)) throw Error("invalid prime or exponent");
  const digits=x=>String(x).length;
  function exponentCap(primes,p) {
    let top=10n**BigInt(digits(p)+1), bottom=1n;
    for(const x of primes)if(x!==p){bottom*=BigInt(x);top*=10n**BigInt(digits(x)+1);}
    let a=1,v=BigInt(p);while(v*bottom<top*BigInt(a)){a++;v*=BigInt(p);}return a-1;
  }
  const unconditional=exponentCap(all,q),required=[2,5].filter(p=>e%p===0);
  const support=all.filter(p=>p<q&&(![2,5].includes(p)||required.includes(p)));
  const bound=exponentCap([...support,q],q);
  if(e>bound)return {q,e,unconditional,bound,excluded:true};
  const left=support.slice(0,split),right=support.slice(split),choices=new Map();
  if(right.some(p=>p<=5))throw Error("nonunit in indexed suffix");
  const tab=n=>10n**BigInt(digits(n)),Q=BigInt(q)**BigInt(e),D=BigInt(String(q)+String(e)),W=tab(D);
  for(const p of support) {
    const opts=required.includes(p)?[]:[[1n,0n,1n,0]];
    const cap=exponentCap([...support,q],p);let power=1n;
    for(let i=1;i<=cap;i++){
      power*=BigInt(p);const c=BigInt(String(p)+String(i));opts.push([power,c,tab(c),i]);
    }
    choices.set(p,opts);
  }
  function traverse(part,remaining,leading,top,den,callback) {
    const bounds=Array.from({length:part.length+1},(_,j)=>{
      let a=Q*den,b=W*top;for(const p of part.slice(j).concat(remaining)){a*=BigInt(p);b*=10n*tab(p);}return [a,b];
    });
    function walk(i,n,c,w) {
      const [a,b]=bounds[i];
      if(n*a>=(leading?c+1n:w)*b)return false;
      if(i===part.length){callback(n,c,w);return true;}
      for(const [power,term,width,ex] of choices.get(part[i])){
        const ok=walk(i+1,n*power,c*width+term,w*width);
        if(inverseMethod==="euclid"&&!ok&&!leading&&part[i]>=11&&ex>=1)break;
      }
      return true;
    }
    walk(0,1n,0n,1n);
  }
  const modulus=inverseMethod==="euclid"?1000000:10000000, bigMod=BigInt(modulus);
  const bucket=new Int32Array(modulus),next=[],ns=[],cs=[];
  let gain=0n,den=1n;
  traverse(left,right,true,1n,1n,(n,c)=>{
    const i=Number(n%bigMod);next.push(bucket[i]);bucket[i]=ns.length+1;ns.push(n);cs.push(c);
    if((c+1n)*den>gain*n){gain=c+1n;den=n;}
  });
  function inverse(a,m) {
    if(inverseMethod==="digit"){
      const u={1:1,3:7,7:3,9:9}[a%10];let x=u;
      for(let b=10;b<m;b*=10){const err=((a*x-1)/b)%10;if(!Number.isInteger(err))throw Error("digit lift");x+=((10-err*u%10)%10)*b;}
      if(a*x%m!==1)throw Error("decimal unit inverse");return x;
    }
    let r=m,s=a,t=0,u=1;
    while(s){const c=Math.floor(r/s);[r,s]=[s,r-c*s];[t,u]=[u,t-c*u];}
    if(r!==1)throw Error("unit required");return(t%m+m)%m;
  }
  let suffixes=0,coarse=0,whole=0;const hits=[];
  traverse(right,[],false,gain,den,(n,c,w)=>{
    n*=Q;c=c*W+D;w*=W;suffixes++;
    const m=w<bigMod?Number(w):modulus,small=BigInt(m),res=Number(c%small)*inverse(Number(n%small),m)%m;
    for(let b=res;b<modulus;b+=m)for(let j=bucket[b];j!==0;j=next[j-1]){
      coarse++;const product=ns[j-1]*n;
      if((product-c)%w!==0n)continue;
      whole++;if(product===cs[j-1]*w+c)hits.push({product:String(product),leftProduct:String(ns[j-1]),leftCode:String(cs[j-1]),rightProduct:String(n),rightCode:String(c)});
    }
  });
  return {q,e,unconditional,bound,excluded:false,split,prefixes:ns.length,suffixes,coarse,whole,hits};
}
