const big=BigInt;
function mod(x,n){const r=x%n;return r>=0n?r:r+n}
function gcd(x,y){while(y){const r=x%y;x=y;y=r}return x>=0n?x:-x}
function power(x,e,n){let v=1n;while(e){if(e&1n)v=v*x%n;x=x*x%n;e>>=1n}return v}
function lossless(s){return JSON.parse(s.replace(/("(?:\\.|[^"\\])*")|(-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)/g,(all,str,num)=>str||'"'+num+'"'))}
function terminal(n,tree,seen=new Set()){
 if(n===2n||seen.has(n))return;
 if(n<3n||n>=2n**64n||!tree[String(n)])throw Error("terminal leaf");
 let prod=1n;
 for(const v of tree[String(n)]){
   const [q,e,a]=v.map(big);
   if(!(q>=2n&&q<n&&e>0n&&e<64n&&a>1n&&a<n))throw Error("invalid terminal item");
   terminal(q,tree,seen);prod*=q**e;
   if(power(a,n-1n,n)!==1n||gcd(power(a,(n-1n)/q,n)-1n,n)!==1n)throw Error("Lucas congruence");
 }
 if(prod!==n-1n)throw Error("incomplete factorization");seen.add(n);
}
function link(z){
 const [n,q,a,b,x,y]=['n','q','a','b','x','y'].map(k=>big(z[k]));
 if(!(1n<q&&q<n&&x>=0n&&x<n&&y>=0n&&y<n))throw Error('invalid order or coordinates');
 if(mod(y*y-x*x*x-a*x-b,n)!==0n||gcd(6n*(4n*a*a*a+27n*b*b),n)!==1n)throw Error('singular curve or point');
 const u=q-1n;if(!(u*u>n&&(u*u+n)**2n>4n*(u+2n)**2n*n))throw Error('Hasse threshold');
 const [point,counter]=multiply(n,a,x,y,q);
 if(point!==null)throw Error('incorrect order');
 return [q,counter];
}
function multiply(n,a,x,y,k){
 let units=1n;
 let counter=0;
 const R=u=>mod(u,n);
 const keep=v=>{units=units*v%n};
 function twice(P){
   if(P===null)return null;
   const [X,Y,Z]=P;
   if(Y===0n)return null;
   keep(Y);counter++;
   const xx=X*X%n, yy=Y*Y%n, yyyy=yy*yy%n, zz=Z*Z%n;
   const S=4n*X*yy%n,M=R(3n*xx+a*(zz*zz%n)),X3=R(M*M-2n*S);
   return [X3,R(M*(S-X3)-8n*yyyy),2n*Y*Z%n];
 }
 function plusBase(P){
   if(P===null)return [x,y,1n];
   const [X,Y,Z]=P;
   const Z2=Z*Z%n, U=x*Z2%n,V=y*(Z2*Z%n)%n,H=R(U-X),r=R(V-Y);
   if(H===0n){
     if(r===0n)return twice(P);
     if(R(V+Y)!==0n)throw Error('ambiguous vertical case');
     return null;
   }
   keep(H);counter++;
   const H2=H*H%n,H3=H2*H%n,XH2=X*H2%n;
   const X3=R(r*r-H3-2n*XH2);
   return [X3,R(r*(XH2-X3)-Y*H3),Z*H%n];
 }
 let point=null;
 for(const bit of k.toString(2)){point=twice(point);if(bit==='1')point=plusBase(point)}
 if(gcd(units,n)!==1n)throw Error('nonunit projective group branch');
 return [point,counter];
}
function check(cert){
 let next=big(cert.prime),ops=0;
 for(const z of cert.links){
   if(big(z.n)!==next)throw Error('chain mismatch');
   const [q,n]=link(z);next=q;ops+=n;
 }
 if(next!==big(cert.leaf))throw Error('incorrect final child');
 const seen=new Set();terminal(next,cert.lucas,seen);
 return {links:cert.links.length,projective_group_operations:ops,terminal_nodes:seen.size};
}
function inverse(a,n){
 let x=n,y=mod(a,n),u=0n,v=1n;
 while(y){const k=x/y;[x,y]=[y,x-k*y];[u,v]=[v,u-k*v]}
 if(x!==1n)throw Error('nonunit inverse');return mod(u,n);
}
function probable(n){
 if(n<2n)return false;
 for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n===p)return true;if(n%p===0n)return false}
 let d=n-1n,h=0;while(d%2n===0n){d/=2n;h++}
 for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
  if(a%n===0n)continue;let x=power(a,d,n);if(x===1n||x===n-1n)continue;
  let hit=false;for(let j=1;j<h;j++){x=x*x%n;if(x===n-1n){hit=true;break}}
  if(!hit)return false;
 }return true;
}
function divisor(n){
 for(let i=2n;i<=101n;i++)if(n%i===0n)return i;
 for(let c=1n;;c++){
  let x=2n,y=2n,d=1n;
  for(let it=0;it<300000&&d===1n;it++){
   x=(x*x+c)%n;y=(y*y+c)%n;y=(y*y+c)%n;d=gcd(x-y,n);
  }
  if(d>1n&&d<n)return d;
 }
}
function factors(n,out){
 if(n===1n)return;
 if(probable(n)){out.set(n,1+(out.get(n)||0));return}
 const d=divisor(n);factors(d,out);factors(n/d,out);
}
function pratt(n,table){
 if(n===2n||table[String(n)])return;
 if(n<=2n||n>=2n**64n)throw Error('unsupported final integer');
 const fac=new Map();factors(n-1n,fac);let prod=1n;const rows=[];
 for(const [q,e] of fac){
  pratt(q,table);prod*=q**BigInt(e);let a=2n;
  while(a<n&&(power(a,n-1n,n)!==1n||gcd(power(a,(n-1n)/q,n)-1n,n)!==1n))a++;
  if(a===n)throw Error('missing Lucas proof');
  rows.push([String(q),e,String(a)]);
 }
 if(prod!==n-1n)throw Error('factor product');table[String(n)]=rows;
}
function checkRaw(data,root){
 const m=big(root.m),sq=m*m,k=big(root.k),A=big(root.a);
 if(!(m===k*(1n<<A)+1n&&k>0n&&k<(1n<<A)&&power(big(root.w),(m-1n)/2n,m)===m-1n))throw Error('root');
 const i=Number(data.index),j=Number(data.alternative);
 if(!(i>=2&&j>=2&&i!==j&&data.coordinate==='squared'))throw Error('indices');
 const f=[0n,1n];while(f.length<=Math.max(i,j))f.push(f[f.length-1]+f[f.length-2]);
 const D=f[j]**2n-f[i]**2n;const prime=sq-D;
 if(f[j]%2n!==f[i]%2n||f[i]**2n+1n>2n*m||D!==big(data.displacement)||prime!==big(data.prime)||prime<3n||prime%2n!==1n)throw Error('displacement');
 let n=prime,ops=0,cofactorOps=0;
 for(const row of data.raw_PARIGP_steps){
  const C=big(row[0]),trace=big(row[1]),co=big(row[2]),a=mod(big(row[3]),n),x=mod(big(row[4][0]),n),y=mod(big(row[4][1]),n);
  const order=n+1n-trace;if(C!==n||trace*trace>=4n*n||co<1n||order%co!==0n)throw Error('raw order');
  const q=order/co,b=mod(y*y-x*x*x-a*x,n);const [P,cnt]=multiply(n,a,x,y,co);
  if(P===null)throw Error('cofactor killed point');cofactorOps+=cnt;
  const inv=inverse(P[2],n),inv2=inv*inv%n,xx=P[0]*inv2%n,yy=P[1]*(inv*inv2%n)%n;
  const [child,num]=link({n,q,a,b,x:xx,y:yy});if(child!==q)throw Error('child');ops+=num;n=q;
 }
 const rows={};pratt(n,rows);const seen=new Set();terminal(n,rows,seen);
 return {index:i,alternative:j,prime:String(prime),links:data.raw_PARIGP_steps.length,order_operations:ops,cofactor_operations:cofactorOps,terminal_nodes:seen.size,terminal:String(n)};
}
function certifyAll(limit){
 const composite=new Uint8Array(limit+1);composite[0]=composite[1]=1;
 for(let p=2;p*p<=limit;p++)if(!composite[p])for(let k=p*p;k<=limit;k+=p)composite[k]=1;
 const tree={},hit=[],unproved=[],seen=new Set();let bad=0;
 for(let m=5;m<=limit;m++)if(!composite[m]){
   const n=BigInt(m)*BigInt(m)+144n;
   if(!probable(n)){bad++;continue}
   pratt(n,tree);terminal(n,tree,seen);
   hit.push(m);
 }
 return {tree,positive:hit,negative_compositeness_witnesses:bad,recursive_nodes:seen.size};
}

console.log(JSON.stringify(certifyAll(1000000)));
