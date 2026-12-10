const defs=[[11,10,[5],[3]],[31,30,[5],[4]],[13,28,[7],[1]],[29,14,[7],[2]],[211,42,[7],[3]],[421,84,[7],[4]],[71,70,[5,7],[1,5]],[911,70,[5,7],[1,6]],[141961,140,[5,7],[2,5]],[89,44,[11],[1]],[199,22,[11],[2]],[19801,132,[11],[3]],[9901,66,[11],[4]],[331,110,[5,11],[2,10]],[79,78,[13],[1]],[233,52,[13],[2]],[521,26,[13],[3]],[859,78,[13],[4]],[135721,156,[13],[5]],[131,130,[5,13],[2,12]]];
function primary(defs){
 const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 const rows=[];let mod=2n,res=1n,checks=0;
 for(const [p,P,S,hit] of defs){
  for(let d=2;d*d<=p;d++)if(p%d===0)throw Error("composite");
  const F=[0];let a=0,b=1;
  for(let j=1;j<=P;j++){[a,b]=[b,(a+b)%p];if(j<P)F.push(a);if(a===0&&b===1&&j!==P)throw Error("period short");}
  if(a!==0||b!==1)throw Error("period wrong");
  const L=lcm(12,P/gcd(P,6));
  const units=[];for(let u=1;u<L;u+=12)if(S.every(q=>u%q))units.push(u);
  if(L!==12*S.reduce((a,b)=>a*b,1)||units.length!==S.reduce((a,b)=>a*(b-1),1))throw Error("support");
  const hits=units.filter(u=>S.every((q,i)=>u%q===hit[i]));if(hits.length!==1)throw Error("target");
  const z=F[(6*hits[0])%P];if(z===0)throw Error("zero");
  for(const u of units){checks++;if((F[(6*u)%P]===z)!==S.every((q,i)=>u%q===hit[i]))throw Error("fiber");}
  let k=0n;while((res+k*mod)%BigInt(p)!==BigInt(z))k++;
  res+=k*mod;mod*=BigInt(p);rows.push({p,P,S,hit,z});
 }
 const vars=[5,7,11,13];let total=0,avoid=0,first=0;const hist={},fail={};let union=0;
 for(let u=1;u<12*5*7*11*13;u+=12){if(vars.some(p=>u%p===0))continue;total++;const bad=rows.filter(r=>r.S.every((q,i)=>u%q===r.hit[i]));union+=bad.length;hist[bad.length]=(hist[bad.length]||0)+1;
 if(!bad.length){avoid++;if(!first)first=u;}else{let p=Math.min(...bad.map(r=>Math.max(...r.S)));fail[p]=(fail[p]||0)+1;}
 }
 const fibers=vars.map(q=>{const vals=[];for(let h=1;h<=4;h++){let n=0;for(let v=1;v<q;v++){if(rows.some(r=>Math.max(...r.S)===q&&r.S.every((p,i)=>(p===q?v:h)===r.hit[i])))n++;}vals.push(n);}return {q,vals}});
 return {rows,mod:mod.toString(),res:res.toString(),checks,total,avoid,first,hist,union,fail,fibers}
}
function audit(defs,A){
 function fib(n,p){if(n===0)return [0,1];const [a,b]=fib(Math.floor(n/2),p);const c=a*((2*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d];}
 const vars=[5,7,11,13],L=12*vars.reduce((a,b)=>a*b,1),M=BigInt(A.mod),R=BigInt(A.res);
 const primes=new Uint8Array(400);primes.fill(1,2);for(let d=2;d*d<400;d++)if(primes[d])for(let j=d*d;j<400;j+=d)primes[j]=0;
 let product=2n;const seen=new Set();
 for(const [p,P,S,hit] of defs){if(seen.has(p)||p>=400*400)throw Error("prime bounds");seen.add(p);for(let d=2;d*d<=p;d++)if(primes[d]&&p%d===0)throw Error("composite");
 if(fib(P,p).join()!=="0,1")throw Error("period");for(let d=1;d<P;d++)if(P%d===0&&fib(d,p).join()==="0,1")throw Error("proper period");
 product*=BigInt(p);}
 if(product!==M||R%2n!==1n||R<0n||R>=M)throw Error("CRT");
 const inv=(a,m)=>{for(let t=1;t<m;t++)if(a*t%m===1)return t;throw Error("inverse")};
 const id=[12,...vars],coef=id.map(q=>L/q*inv((L/q)%q,q));
 let total=0,checks=0,avoid=0,union=0,successMass=0,distMass=0;const hist={},orderFails={};
 const denom=2*6*6*7*5*6;
 for(let a=1;a<5;a++)for(let b=1;b<7;b++)for(let c=1;c<11;c++)for(let d=1;d<13;d++){
  const X=[a,b,c,d],u=(coef[0]+X.reduce((s,x,j)=>s+x*coef[j+1],0))%L;
  const bad=[];
  for(const [p,P,S,hit] of defs){const isBad=BigInt(fib(6*u,p)[0])===R%BigInt(p);if(isBad!==S.every((q,i)=>X[vars.indexOf(q)]===hit[i]))throw Error("predicate");checks++;if(isBad)bad.push(Math.max(...S));}
  total++;union+=bad.length;hist[bad.length]=(hist[bad.length]||0)+1;if(!bad.length)avoid++;
  let w=0;
  if(a<=2&&(a===1||b===6)&&!bad.includes(11)&&!bad.includes(13)){
   const D=a===1?2*6*6*7:2*5*6;if(denom%D)throw Error("mass scale");w=denom/D;
  }
  distMass+=w;if(!bad.length)successMass+=w;
 }
 function perm(arr){if(!arr.length)return [[]];return arr.flatMap((x,i)=>perm(arr.filter((_,j)=>j!==i)).map(p=>[x,...p]));}
 for(const order of perm(vars)){let prefixes=[{}],dead=0;for(const q of order){
   const next=[];for(const pre of prefixes){let good=0;for(let v=1;v<q;v++){const x={...pre,[q]:v};const blocked=defs.some(([, ,S,hit])=>S.every((p,i)=>x[p]===hit[i]));if(!blocked){good++;next.push(x);}}if(!good)dead++;}
   prefixes=next;
 }if(!dead||prefixes.length!==30)throw Error("greedy counterexample");orderFails[order.join(",")]=dead;}
 if(total!==A.total||avoid!==A.avoid||union!==A.union||JSON.stringify(hist)!==JSON.stringify(A.hist)||distMass!==denom||successMass*2!==denom)throw Error("audit disagreement");
 if(avoid*96!==total)throw Error("lower bound");
 return {status:"PASS",total,avoid,union,checks,distMass,successMass,denom,orders:Object.keys(orderFails).length,orderFails,delta:["1/2","1/6","1/2","1/2"],failureBounds:["0","1/2","0","0"],certifiedLower:"1/96"};
}
const A=primary(defs), B=audit(defs,A);console.log(JSON.stringify({A,B},null,2));
