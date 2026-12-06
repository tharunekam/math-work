function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }

function pellEightModels(digits,extent){
  const max=10n**BigInt(digits),rows=[],stats={heights:0,testedIndices:0,valid:0},seen=new Set;
  for(let old=0n,h=1n;h.toString().length<=extent;[old,h]=[h,6n*h-old]){
    if(h===1n||h%2n===0n)continue;
    const B=8n*h,N=2n*h+1n,K=(h+1n)/2n;
    if(!square(1n+B*h))throw Error('Pell height');stats.heights++;
    function add(j,p,q,side){const X=K*p*p-1n,Y=K*q*q-1n,w=K*p*q-N,C=(p+q)**2n-8n;
      if(C>max)return false;stats.testedIndices++;
      if(w<=0n||w%h!==0n||X<=0n||Y<=0n)return true;
      if((BigInt(j)-2n)*(BigInt(j)+1n)%h!==0n)throw Error('divisibility');
      const R=w/h,marks=[h,X,Y,R];if(new Set(marks.map(String)).size<4)return true;
      if(C!==1n+B+8n*w||!marks.every(x=>square((1n+x)*(1n+B*x)*(1n+C*x))))throw Error('known mark');
      const key=[B,C].join(',');if(seen.has(key))return true;seen.add(key);stats.valid++;
      rows.push({abc:['1',String(B),String(C)],marks:marks.map(String),src:[String(h),j,side]});return true;}
    for(let j=0,p=1n,q=4n*h;add(j,p,q,1);j++,[p,q]=[q,2n*N*q-p]){}
    for(let j=-1,p=2n,q=1n;add(j,p,q,-1);j--,[p,q]=[2n*N*p-q,p]){}
  }return {digits,extent,stats,models:rows};
}
function qmul([a,b],[c,d],D) {
  return [a*c+D*b*d,a*d+b*c];
}
function v2(n) {
  let count=0;
  while(n && n%2n===0n){n/=2n;count++;}
  return count;
}
function lifts(S) {
  if(S<5n||S%2n===0n)throw Error("Odd positive specialization required");
  const C=S*S-8n, bound=2*v2(C-1n)+7, xs=new Map;
  let words=0,integral=0;
  for(let i=0;i<=2;i++)for(let k=0;k<=2;k++) {
    const e=(i+k)%2;
    let base=e?[S,1n]:[1n,0n];
    for(const [d,n] of [[-2n,i],[-4n,2-i],[2n,k],[4n,2-k]]) {
      for(let j=0;j<n;j++)base=qmul(base,[S+d,1n],C);
    }
    if(i%2)base=base.map(a=>-a);
    const den=16n*2n**BigInt((4-i-k+3*e)/2);
    if(base[0]**2n-C*base[1]**2n!==den**2n*(C-1n)**2n)throw Error('Normalized norm');
    for(const sign of [-1,1]) {
      let [H,V]=base,D=den;
      for(let m=0;m<=bound;m++) {
        if(m>0||sign===1) {
          words++;
          const num=H-(C+1n)*D,div=2n*C*D;
          if(num>0n&&num%div===0n) {
            const x=num/div;
            if(V%(2n*D)!==0n||(V/(2n*D))**2n!==(1n+x)*(1n+C*x))throw Error('Binary input');
            integral++;if(!xs.has(x))xs.set(x,[i,k,sign*m]);
          }
        }
        if(m<bound){[H,V]=qmul([H,V],[S*S-4n,BigInt(sign)*S],C);D*=4n;}
      }
    }
  }
  return {bound,words,integral,xs};
}
function liftCorpus(rows) {
  const z={models:0,words:0,integral:0,unique:0,maxBound:0,hits:[]};
  for(const row of rows) {
    const [a,b,c]=row.abc.map(BigInt),S=isqrt(c+8n);
    if(a!==1n||S*S!==c+8n)throw Error('Invalid chart');
    const p=lifts(S);z.models++;z.words+=p.words;z.integral+=p.integral;
    z.unique+=p.xs.size;z.maxBound=Math.max(z.maxBound,p.bound);
    for(const [x,tag] of p.xs)if(square(1n+b*x))z.hits.push({src:row.src,x:String(x),tag});
  }
  return z;
}
function primes(max) {
  const bad=new Uint8Array(max+1),out=[];
  for(let i=2;i<=max;i++)if(!bad[i]){
    if(i>2)out.push(i);for(let j=i*i;j<=max;j+=i)bad[j]=1;
  }
  return out;
}
function cycle(h,p,select) {
  const a=Number(h%BigInt(p)),t=(4*a+2)%p,second=4*a%p,w=[];
  let x=1,y=second;
  do {w.push(select(x,y));[x,y]=[y,((t*y-x)%p+p)%p];if(w.length>4*p+4)throw Error('Finite order');}while(x!==1||y!==second);
  return w;
}
function residue(v,m){return (v%m+m)%m;}
function squares(p){const r=new Uint8Array(p);for(let i=0;i<p;i++)r[i*i%p]=1;return r;}
function applyMask(vals,count,mask){
  let n=0;for(let i=0;i<count;i++){const j=vals[i];if(mask[residue(j,mask.length)])vals[n++]=j;}return n;
}
function binaryCorpus(rows,limit){
  const ps=primes(2000),z={models:0,eligible:0,sieveChecks:0,primesUsed:0,maxPrime:0,survivors:[]};
  for(const row of rows){
    const h=BigInt(row.src[0]),j=row.src[1],K=(h+1n)/2n,C=BigInt(row.abc[2]),vals=new Int32Array(2*limit+1);
    let n=0;for(let i=-limit;i<=limit;i++)if(i!==j&&i!==j+1)vals[n++]=i;z.eligible+=n;
    for(const p of ps){
      if(!n)break;const P=BigInt(p),k=Number(K%P),c=Number(C%P),qr=squares(p);if(!k||!c)continue;
      const mask=cycle(h,p,x=>qr[k*((1+c*((k*x%p*x+p-1)%p))%p)%p]);if(!mask.includes(0))continue;
      if(![j,j+1].every(s=>mask[residue(s,mask.length)]))throw Error('Known orbit input');
      z.sieveChecks+=n;n=applyMask(vals,n,mask);z.primesUsed++;z.maxPrime=Math.max(z.maxPrime,p);
    }
    z.models++;if(n)z.survivors.push([row.src,n]);
  }
  return z;
}
function evaluateLift(h,j) {
  let a=1n,b=4n*h;const N=2n*h+1n,K=(h+1n)/2n,B=8n*h;
  for(let k=0;k<Math.abs(j);k++)[a,b]=j<0?[2n*N*a-b,a]:[b,2n*N*b-a];
  const S=a+b,w=K*a*b-N,C=S*S-8n;if(S%8n!==5n||w<=0n||w%h||C<=B)return null;
  const X=(S-5n)/8n;if(X<=0n||!square(1n+B*X))return null;
  const marks=[h,K*a*a-1n,K*b*b-1n,w/h];return {h:String(h),j,S:String(S),C:String(C),X:String(X),extra:!marks.includes(X),distinct:new Set(marks.map(String)).size};
}
function movingBound(limit) {
  const z={limit,heights:0,indices:0,regularSigns:0,afterEight:0,primeTests:0,lastPrime:0,survivors:[]}, ps=primes(3000);
  for(let old=0n,h=1n;h<=BigInt((limit+2)*(limit+1));[old,h]=[h,6n*h-old]){
    if(h%2n===0n)continue;z.heights++;const H=Number(h),vals=new Int32Array(2*limit+1);
    const eight=cycle(h,8,(u,v)=>(u+v)%8===5);let n=0;
    for(let j=-limit;j<=limit;j++){z.indices++;
      if(j===2||j===-1||(j-2)*(j+1)%H)continue;z.regularSigns++;
      if(eight[residue(j,eight.length)])vals[n++]=j;
    }
    z.afterEight+=n;
    for(const p of ps){if(!n)break;const hm=Number(h%BigInt(p)),qs=squares(p);
      const mask=cycle(h,p,(a,b)=>qs[residue(1+hm*((a+b)%p-5),p)]);if(!mask.includes(0))continue;
      z.primeTests+=n;n=applyMask(vals,n,mask);z.lastPrime=Math.max(z.lastPrime,p);
    }
    for(let i=0;i<n;i++){if(Math.abs(vals[i])>15000)throw Error('Large survivor needs exact backsubstitution');const row=evaluateLift(h,vals[i]);if(row)z.survivors.push(row);}
  }
  return z;
}function numberGcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function inverse(a,m){let b=m,u=1n,v=0n;while(b){const q=a/b;[a,b]=[b,a%b];[u,v]=[v,u-q*v];}if(a!==1n)throw Error('CRT moduli');return(u%m+m)%m;}
function regularResidues(h){
  let n=Number(h);if(!Number.isSafeInteger(n))throw Error('factor range');const powers=[];
  for(let p=2;p*p<=n;p+=p===2?1:2){if(n%p)continue;let e=0;do{n/=p;e++;}while(n%p===0);powers.push([p,e]);}
  if(n>1)powers.push([n,1]);let M=1n,R=[0n];
  for(const[p,e] of powers){const P=BigInt(p);let m=P,v=[...new Set([2n%P,P-1n])];
    for(let j=1;j<e;j++){const next=[];for(const x of v)for(let b=0;b<p;b++){const y=x+BigInt(b)*m;if((y-2n)*(y+1n)%(m*P)===0n)next.push(y);}m*=P;v=next;}
    const I=inverse(M%m,m),r=[];for(const x of R)for(const y of v){const u=((y-x)*I%m+m)%m;r.push(x+M*u);}R=r;M*=m;
  }
  if(M!==h||R.some(x=>(x-2n)*(x+1n)%h))throw Error('root lift');
  return R;
}
function unrestricted(h,step,pmax){
 const mods=[];for(const p of [8,...primes(pmax)]){const H=Number(h%BigInt(p)),qr=squares(p);
   const mask=cycle(h,p,(a,b)=>p===8?Number((a+b)%8===5):qr[residue(1+H*((a+b)%p-5),p)]);
   const T=mask.length,t=T/numberGcd(T,Number(h%BigInt(T)));if(step%t===0&&mask.includes(0))mods.push({p,T,t,mask});
 }
 const branches=[];for(const r of regularResidues(h)){let v=Int32Array.from({length:step},(_,i)=>i),n=step;const used=[];
   for(const {p,T,t,mask} of mods){const H=Number(h%BigInt(T)),b=Number(r%BigInt(T));const g=Array.from({length:t},(_,i)=>mask[(H*i+b)%T]);if(!g.includes(0))continue;const m=applyMask(v,n,g);if(m<n)used.push(p);n=m;if(!n)break;}
   branches.push({r:String(r),remaining:n,used});
 }
 return {h:String(h),step,branches};
}
const rows=pellEightModels(1200,120).models;
const result={binary:binaryCorpus(rows,1000000),moving:movingBound(1000000),lifts:liftCorpus(rows),control:liftCorpus([{abc:['1','8','28440881'],src:['1',4]}])};

result.allIndex=[unrestricted(35n,55440,2000),unrestricted(1189n,55440,2000),unrestricted(40391n,55440,2000),unrestricted(1372105n,55440,2000),unrestricted(46611179n,55440,2000),unrestricted(1583407981n,360360,5000),unrestricted(53789260175n,55440,2000),unrestricted(1827251437969n,360360,5000),unrestricted(62072759630771n,360360,5000),unrestricted(2108646576008245n,360360,5000)];
console.log(JSON.stringify(result,null,2));
