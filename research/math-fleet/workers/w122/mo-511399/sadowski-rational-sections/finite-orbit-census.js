function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r}return a}
function sqrtn(n){if(n<0n)throw Error('negative');if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function rat(n,d=1n){if(!d)throw Error('zero denominator');if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
function plus(a,b){let h=gcd(a[1],b[1]);return rat(a[0]*(b[1]/h)+b[0]*(a[1]/h),(a[1]/h)*b[1])}
function neg(a){return [-a[0],a[1]]}
function sub(a,b){return plus(a,neg(b))}
function times(a,b){let h=gcd(a[0],b[1]),g=gcd(b[0],a[1]);return [(a[0]/h)*(b[0]/g),(a[1]/g)*(b[1]/h)]}
function div(a,b){if(b[0]===0n)throw Error('zero denominator');return times(a,b[0]>0n?[b[1],b[0]]:[-b[1],-b[0]])}
function same(a,b){return a[0]===b[0]&&a[1]===b[1]}
function num(n){return [BigInt(n),1n]}
function elliptic(t,s,bound){
 const b=12n*t+7n,c=12n*t*t+19n*t+8n,A=b*c,B=b+c+A,C=1n+b+c,AC=num(A*C),S2=num(2n*B),S3=num(3n),aa=num(A),bb=num(B);
 const five=[t,4n*t+1n,(21n*t+13n+3n*s)/2n,(21n*t+13n-3n*s)/2n,(16n*t*t+20n*t+5n)*(144n*t**3n+276n*t*t+157n*t+24n)]
 function point(x){let z=(1n+x)*(1n+b*x)*(1n+c*x),y=sqrtn(z);if(y*y!==z)throw Error('off curve');return [num(A*x),num(A*y)]}
 function inv(p){return p?[p[0],neg(p[1])]:null}
 function add(p,q){if(!p)return q;if(!q)return p;let [x,y]=p,[u,v]=q,m;
  if(same(x,u)){if(same(y,neg(v)))return null;if(!same(y,v))throw Error('invalid equal abscissas');m=div(plus(plus(times(S3,times(x,x)),times(S2,x)),AC),plus(y,y))}
  else m=div(sub(y,v),sub(x,u));let k=sub(sub(sub(times(m,m),bb),x),u);return [k,sub(times(m,sub(x,k)),y)]}
 const gen=[point(0n),point(five[1]),point(five[2])],tor=[null,[num(-A),num(0)],[num(-c),num(0)],[num(-b),num(0)]];
 let m=gen.map(p=>{let r={0:null};for(let j=1;j<=bound;j++){r[j]=add(r[j-1],p);r[-j]=inv(r[j])}return r});
 let marks=new Set(),examples={},count=0;
 for(let i=0;i<=bound;i++)for(let j=-bound;j<=bound;j++){if(!i&&j<0)continue;let h=add(m[0][i],m[1][j]);for(let k=-bound;k<=bound;k++){if(!i&&!j&&k<0)continue;let q=add(h,m[2][k]);for(let e=0;e<4;e++){let r=add(q,tor[e]);count++;if(!r)continue;let u=r[0];if(u[0]<=0n||u[0]%(A*u[1]))continue;let x=u[0]/(A*u[1]);let y=sqrtn((1n+x)*(1n+b*x)*(1n+c*x));if(y*y!==(1n+x)*(1n+b*x)*(1n+c*x))throw Error('square check');marks.add(String(x));if(!examples[String(x)])examples[String(x)]=[i,j,k,e]}}}
 return {t:String(t),s:String(s),bound,translates:count,distinct_positive:marks.size,marks:[...marks],known:five.map(String),examples,new_marks:[...marks].filter(x=>!five.includes(BigInt(x)))}}
function orbit(seed,index){let [t,s]=seed.map(BigInt);for(let j=0;j<index;j++)[t,s]=[1057n*t+184n*s+736n,6072n*t+1057n*s+4232n];return[t,s]}

const radius=Number(process.argv[2]||3), last=Number(process.argv[3]||10);
const results=[];
for(let index=0;index<=last;index++)for(const seed of [[4,27],[47,274]])results.push({index,...elliptic(...orbit(seed,index),radius)});
process.stdout.write(JSON.stringify(results,null,2)+'\n');
