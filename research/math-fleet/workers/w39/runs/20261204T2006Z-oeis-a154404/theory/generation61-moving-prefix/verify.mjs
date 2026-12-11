function primary(){
 const H=20000,Tmax=12,mark=new Uint8Array(H+1),ps=[];
 for(let i=2;i<=H;i++)if(!mark[i]){ps.push(i);for(let j=i*i;j<=H;j+=i)mark[j]=1}
 const C=[1n];for(let i=0;i<Tmax;i++)C.push(C[i]*BigInt(4*i+2)/BigInt(i+2));
 function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r}
 const result=[];let candidate=0,predicates=0;
 for(const q of ps){if(q<=5||![1,4].includes(q%5))continue;let a=1;while((a*a-a-1)%q!==0)a++;let b=(q+1-a)%q;
  for(let T=1;T<=Tmax;T++){if((q-1)%(4*T))continue;candidate++;let L=(q-1)/(2*T);if(pow(a,L,q)!==1||pow(b,L,q)!==1)continue;
   let x=0,y=1,P=0,f=new Set();do{f.add(x);[x,y]=[y,(x+y)%q];P++}while(x!==0||y!==1);if(L%P)throw Error("period");let u=new Set();for(let t=1;t<=T;t++)for(const z of f){u.add((z+Number(C[t]%BigInt(q)))%q);predicates++}if(2*u.size>q-1)throw Error("support");
   result.push([T,q,P,f.size,u.size]);
  }
 }
 return {candidate,predicates,rows:result};
}

function audit(){
 const H=20000,Tmax=12;function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
 function pair(n,p){if(!n)return[0,1];let [a,b]=pair(Math.floor(n/2),p);let c=a*((2*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d]}
 function binom(n,k){let z=1n;for(let j=1;j<=k;j++)z=z*BigInt(n-j+1)/BigInt(j);return z}
 const C=Array.from({length:Tmax+1},(_,i)=>binom(2*i,i)/BigInt(i+1)),rows=[];let candidate=0,predicates=0;
 for(let q=7;q<=H;q++){if(!prime(q)||![1,4].includes(q%5))continue;
  for(let T=1;T<=Tmax;T++){if((q-1)%(4*T))continue;candidate++;let L=(q-1)/(2*T);const id=n=>{let [a,b]=pair(n,q);return a===0&&b===1};if(!id(L))continue;
   let P=L;for(let d=2;d<=P;d++)if(P%d===0&&prime(d))while(P%d===0&&id(P/d))P/=d;
   const f=new Uint8Array(q),u=new Uint8Array(q);for(let i=0;i<P;i++)f[pair(i,q)[0]]=1;let nf=0,nu=0;for(let r=0;r<q;r++)if(f[r]){nf++;for(let t=1;t<=T;t++){u[(r+Number(C[t]%BigInt(q)))%q]=1;predicates++}}for(const z of u)nu+=z;if(2*nu>q-1)throw Error("support");rows.push([T,q,P,nf,nu]);
  }
 }
 return{candidate,predicates,rows}
}

function weighted(rows){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
 const f=[0n,1n],C=[1n],Y=256,pr=[3n,5n,7n,11n,13n,17n,19n,23n];
 for(let i=2;i<=328;i++)f.push(f[i-1]+f[i-2]);for(let i=0;i<80;i++)C.push(C[i]*BigInt(4*i+2)/BigInt(i+2));
 let scenarios=0,steps=0,skips=0,checks=0,uniqueChecks=0,minSurv=null;
 for(let T=1;T<=80;T++)for(let m=1;m<=T;m++)for(let parity=0;parity<2;parity++){
  let a=4*T+4;while(Number((f[a]+C[m]+1n)%2n)!==parity)a++;
  const h=f[a]+C[m];if(f[a-1]<=C[T])throw Error("gap");
  for(let t=1;t<=T;t++)for(let s=a-1;s<=a+1;s++){if((f[s]+C[t]===h)!==(t===m&&s===a))throw Error("collision");uniqueChecks++}
  if(T>8)continue;scenarios++;
  const all=[];for(let t=1;t<=T;t++)for(let s=2;s<=Y;s++)if(s!==a||t!==m){let z=f[s]+C[t],d=h-z;if(!d)throw Error("zero");let w=1n;for(const p of pr)w*=d%p===0n?p-1n:p-2n;all.push({z,w})}
  let M=2n,R=BigInt(parity),live=all.filter(o=>(o.z+1n)%2n===R);if(gcd(R-h,M)!==1n)throw Error("parity");
  for(const [,q] of rows.filter(z=>z[0]===T).slice(0,10)){
   let qB=BigInt(q),W=live.reduce((a,o)=>a+o.w,0n);if(!W)break;const map=new Map();
   for(const o of live){let r=Number(o.z%qB);map.set(r,(map.get(r)||0n)+o.w)}
   if(2*map.size>q-1)throw Error("mass support");
   const hr=Number(h%qB);if(4n*(map.get(hr)||0n)>W){skips++;continue}
   let b=-1,bw=-1n;for(const [r,w] of map)if(r!==hr&&w>bw){b=r;bw=w}
   if(b<0||2n*qB*bw<3n*W)throw Error("large atom");
   let newlive=live.filter(o=>Number(o.z%qB)!==b),newW=newlive.reduce((a,o)=>a+o.w,0n);
   if(newW!==W-bw||2n*qB*newW>(2n*qB-3n)*W)throw Error("contraction");
   let inv=1n,base=M%qB,e=qB-2n;while(e){if(e&1n)inv=inv*base%qB;base=base*base%qB;e>>=1n}
   let k=(((BigInt(b)-R)%qB+qB)%qB)*inv%qB;R+=M*k;M*=qB;
   if(gcd(R-h,M)!==1n)throw Error("lost protected");
   const independent=all.filter(o=>gcd(R-o.z,M)===1n);if(independent.length!==newlive.length||independent.some((o,i)=>o!==newlive[i]))throw Error("CRT survivors");
   checks+=all.length;steps++;live=newlive;
  }
  if(minSurv===null||live.length<minSurv)minSurv=live.length;
 }
 return{scenarios,steps,skips,checks,uniqueChecks,minSurv}
}

function run(){const p=primary(),a=audit();if(JSON.stringify(p)!==JSON.stringify(a))throw Error("independent disagreement");return{primary:{candidate:p.candidate,predicates:p.predicates,rows:p.rows.length,perT:Array.from({length:12},(_,i)=>p.rows.filter(r=>r[0]===i+1).length),allRows:p.rows},weighted:weighted(p.rows),status:"PASS"}}
console.log(JSON.stringify(run(),null,2));
