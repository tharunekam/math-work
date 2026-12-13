const fs=require('fs'),crypto=require('crypto');
const data=JSON.parse(fs.readFileSync('small-flow-palettes-results.json'));
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const mul=(a,b)=>a*b;
const ab=data[0].anchors;const roots=ab.flat();let M=1n;for(let k=1n;k<=BigInt(Math.max(...roots)-Math.min(...roots));k++)M=M*k/gcd(M,k);
const T=1n+M*BigInt(Math.max(...roots)+100),Q=ab.map(([a,b])=>(T-M*BigInt(a))*(T-M*BigInt(b))),P=Q.reduce(mul,1n),w=Q.map(q=>P/q);
for(let i=0;i<Q.length;i++)for(let j=0;j<i;j++)if(gcd(Q[i],Q[j])!==1n)throw Error('noncoprime');
let A=[],B=[];for(let code=1;code<3**8;code++){let v=code,x=0n,y=0n,s=0;for(let j=0;j<4;j++){let a=v%3;v=Math.floor(v/3);let b=v%3;v=Math.floor(v/3);x+=w[j]*BigInt(a);y+=w[j]*BigInt(b);s+=a+b;}(s%2?B:A).push([x,y]);}
if(A.length!==3280||B.length!==3280||new Set([...A,...B].map(p=>p.join(','))).size!==6560)throw Error('cardinality');
let D=new Set();for(const [a,b] of A)for(const [x,y] of B){let u=a-x,v=b-y;D.add(u*u+v*v)}
let vals=[...D].sort((a,b)=>a<b?-1:a>b?1:0),digest=crypto.createHash('sha256').update(vals.join('\n')+'\n').digest('hex');
const out={n:A.length,K:D.size,pairs:A.length*B.length,gcd:Number(vals.reduce(gcd,0n)),digest,subperiod:[...A,...B].every(([x,y])=>x+y<P)};
if(JSON.stringify(out)!==JSON.stringify(data[0].actual))throw Error('replay mismatch');console.log(JSON.stringify(out));
