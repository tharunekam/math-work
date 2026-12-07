function scan(lo,hi){
const m=6656,plim=50000,sz=1<<19,lim=Number(BigInt(hi)/6656n);
let ps=new Uint8Array(plim+1),pp=[];for(let p=2;p<=plim;p++){if(ps[p])continue;for(let j=p*p;j<=plim;j+=p)ps[j]=1;if(m%p===0)continue;let a=m%p,b=p,s=1,t=0;while(b){let q=Math.floor(a/b);[a,b]=[b,a-q*b];[s,t]=[t,s-q*t]}pp.push([p,((p-s)%p+p)%p])}
let tested=0,live=[],C=((2n**3328n+1n)/(2n**256n+1n))/13313n/39937n;
const st=Date.now();for(let x=Math.floor(Number(lo)/m)+1;x<=lim;x+=sz){let n=Math.min(sz,lim-x+1),buf=new Uint8Array(n);for(const [p,r] of pp){let j=(r-x%p+p)%p;for(;j<n;j+=p)buf[j]=1}for(let i=0;i<n;i++){if(buf[i])continue;let v=BigInt((x+i)*m+1);tested++;if(C%v===0n)live.push(v.toString())}}return {lo:String(lo),hi:String(hi),tested,divisors:live,millis:Date.now()-st,smallPrimePreSieve:plim,form:'6656*k+1'}}

const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
const gcd=(x,y)=>y?gcd(y,x%y):x;
if(C*((2n**256n+1n)*13313n*39937n)!==2n**3328n+1n || gcd(C,2n**512n-1n)!==1n) throw Error("fixed cofactor invariants");
for(const [a,b] of [[32,36],...Array.from({length:7},(_,k)=>[36+k,37+k])]){
  const r=scan(2**a,2**b);console.log(JSON.stringify(r));if(r.divisors.length) throw Error("unexpected divisor");
}
