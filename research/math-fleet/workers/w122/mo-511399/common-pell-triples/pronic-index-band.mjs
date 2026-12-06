function primeTable(limit) {
  const smallest = new Int32Array(limit + 2);
  const primes = [];
  for (let p = 2; p <= limit + 1; p++) {
    if (smallest[p]) continue;
    smallest[p] = p;
    if (p <= limit) primes.push(p);
    for (let j = p*p; j <= limit+1; j += p) {
      if (!smallest[j]) smallest[j] = p;
    }
  }
  return {smallest, primes};
}

function factorOrder(order, smallest) {
  const primes = [];
  let largestPower = 1;
  while (order > 1) {
    const p = smallest[order];
    let power = 1;
    while (order % p === 0) {
      order /= p;
      power *= p;
    }
    primes.push(p);
    largestPower = Math.max(largestPower, power);
  }
  return {primes, largestPower};
}

function isSquare(value, p) {
  if (value===0) return true;
  let n=(p-1)/2, res=1;
  while (n) {
    if (n%2) res=res*value%p;
    value=value*value%p;
    n=Math.floor(n/2);
  }
  return res===1;
}

// Arithmetic in F_p[sqrt(d)]. The prime cap keeps every intermediate below 2^53.
function powerUnit(p,d,P,Q,n) {
  let u=1,v=0;
  while(n) {
    if(n%2) [u,v]=[(u*P+(v*Q%p)*d)%p,(u*Q+v*P)%p];
    [P,Q]=[(P*P+(Q*Q%p)*d)%p,(2*P*Q)%p];
    n=Math.floor(n/2);
  }
  return [u,v];
}


function squareRoot(n) {
  if(n<2n) return n;
  let r=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const q=(r+n/r)>>1n;if(q>=r)return r;r=q;}
}
function exactIndex(t,x,eps,j) {
  const a=t-1n,b=4n*t,r=2n*t-1n;
  let p=1n,q=BigInt(eps);
  for(let i=0;i<j;i++) [p,q]=[r*p+a*q,b*p+r*q];
  const S=2n*p+q,c=t*S*S-1n;
  const product=(1n+a*x)*(1n+b*x)*(1n+c*x);
  return squareRoot(product)**2n===product;
}

export function indexConditions(t,sign,cap,stageCap) {
  const a=t-1,b=4*t,r=2*t-1,ab=a*b,{primes,smallest}=primeTable(cap);
  const stages=Array.from({length:stageCap+1},()=>[]),conditions=[];
  for(const p of primes){
    if(p===2||ab%p===0)continue;
    const d=ab%p, R=r%p;let order=p-(isSquare(d,p)?1:-1);
    for(const factor of factorOrder(order,smallest).primes)while(order%factor===0){
      const [L,M]=powerUnit(p,d,R,1,order/factor);
      if(L!==1||M!==0)break;
      order/=factor;
    }
    const c={p,d,R,order,mod:BigInt(order),ss:new Map,stage:factorOrder(order,smallest).largestPower};
    conditions.push(c);if(c.stage<=stageCap)stages[c.stage].push(c);
  }
  return {t,sign,cap,stageCap,stages,conditions,smallest};
}
export function indexBand(ctx,x) {
  const {t,sign,stages,conditions,smallest,stageCap}=ctx,a=t-1,b=4*t;
  const first=BigInt(1+a*x)*BigInt(1+b*x),X=BigInt(x),T=BigInt(t);
  const B1=BigInt(3*t+1)*first*T*X,B2=(1n-X)*BigInt(t*a)*first,scale=B1+B2;
  const dsc=3n**12n*(B1*B2*(B1-B2))**2n,coef=27n*scale*scale-81n*B1*B2;
  if(dsc<=0n||dsc>=10n**140n||coef>=10n**50n||scale<=0n)throw Error('Height range');
  const bound=10n**BigInt(90+dsc.toString().length);
  let indices=[0n],L=1n,work=0,at=0,peak=1;
  function passes(j,c,mult,tx,off){
    const {p,d,R,order,mod,ss}=c, k=Number(j%mod);
    let s2=ss.get(k);
    if(s2===undefined){
      const [l,m]=powerUnit(p,d,R,1,k);
      const s=(((2+sign)*l+((b+2*sign*a)%p)*m)%p+p)%p;
      s2=s*s%p;
      if(ss.size<2048)ss.set(k,s2);
    }
    return isSquare(mult*((tx*s2+off)%p)%p,p);
  }
  for(let h=1;h<=stageCap;h++){
    const p=h===1?1:smallest[h];let f=h;while(f>1&&f%p===0)f/=p;
    if(h>1&&f===1){
      const old=L;L*=BigInt(p);
      if(indices.length*p>2000000)throw Error('Residue capacity '+h);
      const next=[];for(const i of indices)for(let j=i;j<L&&j<bound;j+=old)next.push(j);
      indices=next;peak=Math.max(peak,indices.length);
    }
    for(const c of stages[h]){
      const p=c.p,mult=((1+a*x)%p)*((1+b*x)%p)%p,tx=t*x%p,off=((1-x)%p+p)%p;
      if(mult===0)continue;
      work+=indices.length;
      indices=indices.filter(j=>passes(j,c,mult,tx,off));if(!indices.length)break;
    }
    at=h;if(!indices.length||L>=bound)break;
  }
  if(indices.length&&L<bound)throw Error('Insufficient final modulus');
  const exact=[];
  for(const j of indices){
    if(j<5000n){if(exactIndex(T,X,sign,Number(j)))exact.push(Number(j));}
    else if(conditions.every(c=>{
      const p=c.p,m=((1+a*x)%p)*((1+b*x)%p)%p;
      return !m||passes(j,c,m,t*x%p,((1-x)%p+p)%p);
    }))throw Error('Unresolved large exponent '+j);
  }
  return {at,peak,work,exact};
}
