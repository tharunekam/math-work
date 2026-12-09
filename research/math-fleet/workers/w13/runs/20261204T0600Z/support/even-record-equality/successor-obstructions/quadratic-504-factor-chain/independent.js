const fs=require('fs');
const base=JSON.parse(fs.readFileSync(process.argv[2],'utf8')), cert=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
const C=76388n,J=504;
const prime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
const D=512n*9n*7n*289n*113n;
for(const [p,e] of [[2,9],[3,2],[7,1],[17,2],[113,1]]){const [,L,x]=base.find(r=>r[0]===p),d=BigInt(p)**BigInt(e);if(BigInt(L)%d||(C*BigInt(x)**2n-452n)%d)throw Error('old divisibility')}
let lo=0n,hi=D;while(lo+1n<hi){const mid=(lo+hi)/2n;if(C*mid*mid-452n>D*D)hi=mid;else lo=mid}
let max=0n,maxRow,profiles=[],count=0;
for(let a=6;a<=41;a++)for(let b=2;(a+1)*(b+1)*4<=506;b++)for(let c=1;(a+1)*(b+1)*(c+1)*2<=506;c++)for(let d=1;(a+1)*(b+1)*(c+1)*(d+1)<=506;d++){
 const t=(a+1)*(b+1)*(c+1)*(d+1),v=2n**BigInt(a)*3n**BigInt(b)*7n**BigInt(c)*113n**BigInt(d);count++;if(v>max){max=v;maxRow=[a,b,c,d,t]}if(4*t<=506)profiles.push([a,b,c,d,t,Math.floor(506/t)]);
}
const out={old_D:String(D),old_tau:360,old_p_threshold:Number(hi),core_rows:count,max_core:String(max),max_row:maxRow,p_threshold:String((max+1n)/13n+1n),profiles,branches:[]};
for(const branch of [13,15]){
 const rows=new Map(base.map(r=>[r[0],r]));for(const r of [...cert.lift,...cert['branch'+branch],...cert.extra.map(([p,x])=>[p,p*p,x])])rows.set(r[0],r);
 const P=Array.from({length:1008},(_,i)=>i+2).filter(prime);if(JSON.stringify([...rows.keys()].sort((a,b)=>a-b))!==JSON.stringify(P))throw Error('prime set');
 const tau=Array(J+1).fill(1);
 for(const [p,L,x] of rows.values()){
  if(x%p===0||L<=J)throw Error('modulus');let t=L;while(t%p===0)t/=p;if(t!==1)throw Error('not power');
  const r=Number((C*BigInt(x)**2n+52n)%BigInt(L));
  if(r>=1&&r<=J&&r!==52)throw Error('saturated');
  const mod=p===2?64:p===3?9:p===17?17:[5,7,11,13].includes(p)?p:1;
  if(r%mod!==(p===2?56:p===17?branch:0))throw Error('wheel');
  for(let q=p,e=1;q<=L;q*=p,e++){const z=r%q;for(let j=z||q;j<=J;j+=q)if(j!==52)tau[j]=tau[j]/e*(e+1)}
 }
 let min=Infinity,ties=[],checks=0;for(let j=1;j<=J;j++){if(j===52)continue;const m=(j===165||j===504?4:2)*tau[j],b=j+2-(j>52?1:0);if(m>b)throw Error('budget '+j);checks+=P.length;if(j>52)min=Math.min(min,b-m);if(m===j+2)ties.push(j)}
 out.branches.push({residue:branch,primes:P.length,checks,j504:4*tau[504],min_earlier_slack:min,ties});
}
console.log(JSON.stringify(out));
