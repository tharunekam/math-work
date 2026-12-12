// Independent integer check of the projection-denominator classification, including non-squarefree norms.
function gcd(a,b){while(b){[a,b]=[b,a%b]}return Math.abs(a);}
function factor(n){let out=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;while(n%p===0){n/=p;e++;}out.push([p,e]);}if(n>1)out.push([n,1]);return out;}
function val(n,p){if(n===0)throw Error("zero");let e=0;while(n%p===0){e++;n/=p;}return e;}
function run(){
 let normals=[],points=[];
 for(let u=1;u<=18;u++)for(let v=0;v<=18;v++)if(gcd(u,v)===1)normals.push([u,v]);
 for(let x=-35;x<=35;x++)for(let y=-35;y<=35;y++)if(gcd(x,y)===1&&(x*x+y*y)%2===1)points.push([x,y]);
 let checked=0,primeChecks=0,overlap=0,powers=0,largestNormFiber=0,largestPointFiber=0,normalCases=0;
 for(const [u,v] of normals){
  let G=u*u+v*v,FG=factor(G),tau=FG.filter(([p])=>p!==2).reduce((s,[p,f])=>s*(f+1),1);
  let fibers=new Map(),count=0;
  for(const [x,y] of points){
   let Q=x*x+y*y,h=u*x+v*y;if(!h)continue;
   let num=4*h*h,den=G*Q*Q,d=gcd(num,den);num/=d;den/=d;
   let FQ=factor(Q),FD=factor(den),primes=new Set([...FG,...FQ,...FD].map(([p])=>p).filter(p=>p!==2));
   for(const p of primes){
    const e=val(Q,p),f=val(G,p),t=val(den,p);
    if(f===0){if(t!==2*e)throw Error("clean");}
    else if(t<=f){if(e>f)throw Error("low");}
    else if(2*e!==t-f&&2*e!==t+f)throw Error("high");
    if(e&&f)overlap++;if(e>1||f>1)powers++;primeChecks++;
   }
   let key=num+"/"+den;if(!fibers.has(key))fibers.set(key,{norms:new Set(),count:0});let F=fibers.get(key);F.norms.add(Q);F.count++;checked++;count++;
  }
  for(const F of fibers.values()){if(F.norms.size>tau||F.count>4*F.norms.size)throw Error("capacity");largestNormFiber=Math.max(largestNormFiber,F.norms.size);largestPointFiber=Math.max(largestPointFiber,F.count);}
  if(4*tau*fibers.size<count)throw Error("palette bound");normalCases++;
 }
 return {normalCases,points:points.length,checked,primeChecks,overlap,powers,largestNormFiber,largestPointFiber};
}

const expected={"normalCases":204,"points":2044,"checked":416698,"primeChecks":1110332,"overlap":67476,"powers":76468,"largestNormFiber":3,"largestPointFiber":8};
const actual=run();if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('replay mismatch');console.log(actual);
