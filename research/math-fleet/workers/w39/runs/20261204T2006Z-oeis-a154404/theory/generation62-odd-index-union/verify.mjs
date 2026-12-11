function run(){
 const H=25000,Tmax=20;
 function modpow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function lcm(a,b){return a/gcd(a,b)*b}
 function primary(){
  const mark=new Uint8Array(H+1),pr=[];for(let i=2;i<=H;i++)if(!mark[i]){pr.push(i);for(let j=i*i;j<=H;j+=i)mark[j]=1}
  const C=[1n];for(let t=0;t<Tmax;t++)C.push(C[t]*BigInt(4*t+2)/BigInt(t+2));
  let rows=[],matches=[],candidates=0,pairChecks=0,predicateChecks=0;
  for(let q of pr){if(q<=5||![1,4].includes(q%5))continue;
   const ks=[];for(let k=3;k<4*Tmax;k+=2)if((q-1)%(2*k)===0)ks.push(k);
   if(!ks.length)continue;let a=1;while((a*a-a-1)%q!==0)a++;let b=(q+1-a)%q;
   const split=k=>(q-1)%(2*k)===0&&modpow(a,(q-1)/k,q)===1&&modpow(b,(q-1)/k,q)===1;
   let ok=ks.filter(split);candidates+=ks.length;for(let k of ok)matches.push([q,k]);
   for(let i=0;i<ks.length;i++)for(let j=i;j<ks.length;j++){let k=ks[i],l=ks[j];if(split(lcm(k,l))!==(ok.includes(k)&&ok.includes(l)))throw Error("primary compositum");pairChecks++}
   if(!ok.length)continue;let x=0,y=1,P=0,f=new Set();do{f.add(x);[x,y]=[y,(x+y)%q];P++}while(x!==0||y!==1);
   for(let k of ok)if((q-1)/k%P!==0)throw Error("period");
   for(let T=1;T<=Tmax;T++){let selected=ok.filter(k=>k>=2*T&&k<=4*T);if(!selected.length)continue;const u=new Set();for(let t=1;t<=T;t++)for(let z of f){u.add((z+Number(C[t]%BigInt(q)))%q);predicateChecks++}if(2*u.size>q-1)throw Error("support");rows.push([q,T,P,f.size,u.size,...selected])}
  }return{rows,matches,candidates,pairChecks,predicateChecks}
 }
 function audit(){
  function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
  function pair(n,p){if(n===0)return[0,1];let [a,b]=pair(Math.floor(n/2),p);let c=a*((2*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d]}
  function cat(t){let c=1n;for(let j=1;j<=t;j++)c=c*BigInt(t+j)/BigInt(j);return c/BigInt(t+1)}
  let C=Array.from({length:Tmax+1},(_,t)=>cat(t)),rows=[],matches=[],candidates=0,pairChecks=0,predicateChecks=0;
  for(let q=7;q<=H;q+=2){if(!prime(q)||modpow(5,(q-1)/2,q)!==1)continue;
   const ks=[];for(let k=3;k<4*Tmax;k+=2)if((q-1)%(2*k)===0)ks.push(k);
   if(!ks.length)continue;const id=n=>{let [a,b]=pair(n,q);return a===0&&b===1};
   let ok=ks.filter(k=>id((q-1)/k));candidates+=ks.length;for(let k of ok)matches.push([q,k]);
   for(let i=0;i<ks.length;i++)for(let j=i;j<ks.length;j++){let k=ks[i],l=ks[j],m=k*l/gcd(k,l);if(id((q-1)/m)!==(ok.includes(k)&&ok.includes(l)))throw Error("audit compositum");pairChecks++}
   if(!ok.length)continue;let P=(q-1)/ok[0];for(let d=2;d<=P;d++)if(P%d===0&&prime(d))while(P%d===0&&id(P/d))P/=d;
   for(let k of ok)if((q-1)/k%P!==0)throw Error("audit period");
   const f=new Uint8Array(q);for(let s=0;s<P;s++)f[pair(s,q)[0]]=1;let nf=f.reduce((a,b)=>a+b,0);
   for(let T=1;T<=Tmax;T++){let selected=ok.filter(k=>k>=2*T&&k<=4*T);if(!selected.length)continue;const u=new Uint8Array(q);for(let t=1;t<=T;t++)for(let z=0;z<q;z++)if(f[z]){u[(z+Number(C[t]%BigInt(q)))%q]=1;predicateChecks++}let nu=u.reduce((a,b)=>a+b,0);if(2*nu>q-1)throw Error("audit support");rows.push([q,T,P,nf,nu,...selected])}
  }return{rows,matches,candidates,pairChecks,predicateChecks}
 }
 const p=primary(),a=audit();if(JSON.stringify(p)!==JSON.stringify(a))throw Error("mismatch");
 return {H,Tmax,candidates:p.candidates,qualified:p.matches.length,pairChecks:p.pairChecks,predicateChecks:p.predicateChecks,unionRows:p.rows.length,distinctPrimes:new Set(p.matches.map(x=>x[0])).size,perT:Array.from({length:Tmax},(_,i)=>{let rows=p.rows.filter(x=>x[1]===i+1);return{T:i+1,union:rows.length,sum:rows.reduce((s,x)=>s+x.length-5,0),maxMultiplicity:Math.max(0,...rows.map(x=>x.length-5))}}),status:"PASS"}
}
console.log(JSON.stringify(run(),null,2));
