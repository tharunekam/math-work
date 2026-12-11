function run(){
 const H=40000,Tmax=10,L=4,Y=220;
 function pow(a,n,q){let r=1;while(n){if(n%2)r=r*a%q;a=a*a%q;n=Math.floor(n/2)}return r}
 function pair(n,q){if(!n)return [0,1];let[a,b]=pair(Math.floor(n/2),q),c=a*((2*b-a+q)%q)%q,d=(a*a+b*b)%q;return n%2?[d,(c+d)%q]:[c,d]}
 function primes(){let s=new Uint8Array(H+1),p=[];for(let q=2;q<=H;q++)if(!s[q]){p.push(q);for(let j=q*q;j<=H;j+=q)s[j]=1}return p}
 function prime(q){if(q<2)return false;for(let i=2;i*i<=q;i++)if(q%i===0)return false;return true}
 function cats(mode){let c=[1n];for(let t=1;t<=Tmax;t++){if(mode===0)c.push(c[t-1]*BigInt(4*t-2)/BigInt(t+1));else{let z=1n;for(let j=1;j<=t;j++)z=z*BigInt(t+j)/BigInt(j);c.push(z/BigInt(t+1))}}return c}
 function inventory(mode){
  let rows=[],scaleChecks=0,supportChecks=0,weighted=0,splitCount=0;
  const qs=mode===0?primes():Array.from({length:H-6},(_,i)=>i+7).filter(prime),C=cats(mode);
  for(let q of qs){if(q<=5||(mode===0?![1,4].includes(q%5):pow(5,(q-1)/2,q)!==1))continue;
   const ks=[];let P=0,f=[];
   if(mode===0){let a=1;while((a*a-a-1)%q!==0)a++;let b=(q+1-a)%q;for(let k=3;k<4*Tmax*2**L;k+=2)if((q-1)%(2*k)===0&&pow(a,(q-1)/k,q)===1&&pow(b,(q-1)/k,q)===1)ks.push(k);if(!ks.length)continue;
    let x=0,y=1,S=new Set();do{S.add(x);[x,y]=[y,(x+y)%q];P++}while(x||y!==1);f=[...S];
   }else{const id=n=>{let[a,b]=pair(n,q);return a===0&&b===1};if(!id(q-1))throw Error("split period");P=q-1;for(let d=2;d<=P;d++)if(P%d===0&&prime(d))while(P%d===0&&id(P/d))P/=d;let ind=(q-1)/P;for(let k=3;k<4*Tmax*2**L;k+=2)if(ind%k===0)ks.push(k);if(!ks.length)continue;
    const S=new Uint8Array(q);for(let i=0;i<P;i++)S[pair(i,q)[0]]=1;for(let i=0;i<q;i++)if(S[i])f.push(i)
   }
   splitCount++;
   for(let T=1;T<=Tmax;T++){
    let J=0,W=0;
    for(let j=0;j<=L;j++){let R=T*2**j,v=ks.filter(k=>k>2*R&&k<4*R);if(v.length){J=Math.max(J,...v);W+=R}if(W>J)throw Error("weighted sum");scaleChecks++}
    if(!J)continue;let S=new Set();for(let t=1;t<=T;t++)for(let z of f){S.add((z+Number(C[t]%BigInt(q)))%q);supportChecks++}
    if((q-1)%J!==0||((q-1)/J)%P!==0||J*S.size>T*(q-1)||W>J)throw Error("support");weighted+=W;rows.push([T,q,J,W,P,S.size])
   }
  }return{rows,scaleChecks,supportChecks,weighted,splitCount}
 }
 const p=inventory(0),a=inventory(1);if(JSON.stringify(p)!==JSON.stringify(a))throw Error("inventory mismatch");
 const f=[0n,1n];for(let s=2;s<=Y;s++)f.push(f[s-1]+f[s-2]);const C=cats(0),wp=[3n,5n,7n,11n,13n,17n,19n,23n];
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a};
 let scenarios=0,steps=0,skips=0,checks=0,stronger=0,maxRatio=0;
 for(let T=1;T<=Tmax;T++)for(let m=1;m<=T;m++)for(let parity=0;parity<2;parity++){
  let ix=4*T+4;while(Number((f[ix]+C[m]+1n)%2n)!==parity)ix++;let h=f[ix]+C[m],all=[];
  for(let t=1;t<=T;t++)for(let s=2;s<=Y;s++)if(s!==ix||t!==m){let z=f[s]+C[t],d=h-z;if(!d)throw Error("collision");let w=1n;for(let q of wp)w*=d%q===0n?q-1n:q-2n;all.push({z,w})}
  let live=all.filter(o=>(o.z+1n)%2n===BigInt(parity)),M=2n,R=BigInt(parity);
  const qs=p.rows.filter(r=>r[0]===T).sort((a,b)=>b[2]-a[2]||a[1]-b[1]).slice(0,12).sort((a,b)=>a[1]-b[1]);scenarios++;
  for(let [,q,J] of qs){let Q=BigInt(q),weight=live.reduce((x,o)=>x+o.w,0n);if(!weight)break;
   let mp=new Map();for(let o of live){let z=Number(o.z%Q);mp.set(z,(mp.get(z)||0n)+o.w)}let hr=Number(h%Q);if((mp.get(hr)||0n)*4n>weight){skips++;continue}
   if(J*mp.size>T*(q-1))throw Error("actual support");
   let b=-1,bw=-1n;for(let [z,w] of mp)if(z!==hr&&w>bw){b=z;bw=w}
   if(b<0||4n*BigInt(T)*(Q*bw-weight)<BigInt(J)*weight)throw Error("weighted contraction");
   let k=0n;while((R+M*k)%Q!==BigInt(b))k++;R+=M*k;M*=Q;
   live=live.filter(o=>Number(o.z%Q)!==b);if(gcd(R-h,M)!==1n)throw Error("protected");
   let fresh=all.filter(o=>gcd(R-o.z,M)===1n);if(fresh.length!==live.length||fresh.some((o,i)=>o!==live[i]))throw Error("CRT audit");checks+=all.length;steps++;if(J>2*T)stronger++;maxRatio=Math.max(maxRatio,J/T)
  }
 }
 return{H,Tmax,L,Y,inventory:{rows:p.rows.length,scaleChecks:p.scaleChecks,supportChecks:p.supportChecks,weighted:p.weighted,splitCount:p.splitCount,maxJ:Math.max(...p.rows.map(r=>r[2]))},crt:{scenarios,steps,skips,checks,stronger,maxRatio},status:"PASS"}
}
console.log(JSON.stringify(run(),null,2));
