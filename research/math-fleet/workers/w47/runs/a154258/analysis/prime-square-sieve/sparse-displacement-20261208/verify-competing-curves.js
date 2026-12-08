const fs=require("node:fs"),path=require("node:path");
const reference=path.join(__dirname,"../../../six-spoke-shearer/reconstructed-inputs");
const cm=require(path.join(reference,"generate-226-elliptic-chain.js"));
const pock=require(path.join(reference,"nine-pocklington.js"));
function verifyCurveChain(links,leaf,pocklington,pock){
 const gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c}return a<0n?-a:a};
 const mod=(x,p)=>(x%p+p)%p;
 function div(a,b,n){
   let r0=n,r1=mod(b,n),t0=0n,t1=1n;
   while(r1){const q=r0/r1;[r0,r1]=[r1,r0%r1];[t0,t1]=[t1,t0-q*t1]}
   if(r0!==1n)throw Error("Nonunit affine denominator");return mod(a*t0,n);
 }
 let certified=BigInt(leaf);
 if(pocklington.done.length!==1||pocklington.done[0]!==String(leaf))throw Error("different elliptic terminal");
 pock.verifyPocklington(pocklington);
 let adds=0,doubles=0;
 for(const row of links.slice().reverse()){
   const [n,q,a,b,x,y]=[row.n,row.q,row.a,row.b,row.x,row.y].map(BigInt);
   if(q!==certified||q>=n||n<5n||gcd(n,6n*(4n*a*a*a+27n*b*b))!==1n||mod(y*y-x*x*x-a*x-b,n)!==0n)throw Error("Link conditions");
   // If r is a proper prime divisor at most sqrt(n), Hasse gives q <= (sqrt(r)+1)^2.
   // With u=q-1 the desired strict separation is equivalent to (u^2+n)^2>4n(u+2)^2 with u^2>n.
   const u=q-1n;
   if(u*u<=n||(u*u+n)**2n<=4n*n*(u+2n)**2n)throw Error("Hasse comparison failed");
   function add(P,Q){
     if(!P)return Q;if(!Q)return P;
     const [x1,y1]=P,[x2,y2]=Q;
     let m;
     if(x1===x2){
       if(mod(y1+y2,n)===0n)return null;
       if(y1!==y2)throw Error("Ambiguous pair over residue ring");
       m=div(3n*x1*x1+a,2n*y1,n);doubles++;
     }else{m=div(y2-y1,x2-x1,n);adds++}
     const x3=mod(m*m-x1-x2,n),y3=mod(m*(x1-x3)-y1,n);return [x3,y3];
   }
   let k=q,T=[x,y],R=null;
   while(k){if(k&1n)R=add(R,T);k>>=1n;if(k)T=add(T,T)}
   if(R!==null)throw Error("Prime-order multiplication failed");
   certified=n;
 }
 return {root:String(certified),leaf:String(leaf),elliptic_links:links.length,affine_additions:adds,affine_doublings:doubles};
}

function verify(row,baseline){
 const inv=(x,msg)=>{if(!x)throw Error(msg);};
 const pow=(a,e,n)=>{let x=1n;for(;e;e>>=1n,a=a*a%n)if(e&1n)x=x*a%n;return x;};
 const m=BigInt(row.root.m),F=1n<<BigInt(row.root.a),k=BigInt(row.root.k),B=BigInt(row.root.B);
 inv(m===F*k+1n&&0n<k&&k<F&&k%2n===1n&&pow(BigInt(row.root.w),(m-1n)/2n,m)===m-1n,"Proth root");
 inv(row.root.m===baseline.m&&row.root.B===baseline.B,"immutable input");
 const r=BigInt(row.group.r),D=BigInt(row.group.displacement),cert=row.certificate;
 const audit=verifyCurveChain(cert.links,cert.leaf,cert.pocklington,pock);
 inv(audit.root===String(r)&&2n<r&&r===m*m-D&&D>B,"competitor primality or displacement");
 const fib=n=>{let a=0n,b=1n;for(let i=0;i<n;i++)[a,b]=[b,a+b];return a;};
 for(const v of row.group.rows){
   const [i,j,s,t]=[v.i,v.j,v.s,v.t],u=BigInt(v.u);
   inv([i,j,s,t].every(z=>Number.isSafeInteger(z)&&z>=2),"bad indices");
   inv(fib(i)+fib(j)**2n===u&&Boolean((fib(i)|fib(j))&1n),"bad given shift");
   inv(u<=B&&m*m+u<(m+1n)**2n&&Boolean((fib(s)|fib(t))&1n),"bad alternative eligibility");
   inv(m*m+u===r+fib(s)+fib(t)**2n,"bad original equation");
 }
 return audit;
}
function verifyRadius(data,baseline){
 const all=new Set(),selected=new Set();
 for(let a=1,b=2;a<=baseline.B;[a,b]=[b,a+b])for(let c=1,d=2;a+c*c<=baseline.B;[c,d]=[d,c+d])
   if(a%2||c%2)all.add(a+c*c);
 const audits=data.map(row=>{const a=verify(row,baseline);for(const v of row.group.rows){
   if(!all.has(v.u)||selected.has(v.u))throw Error("repeated or foreign target");selected.add(v.u);
 }return a;});
 if(selected.size!==all.size||all.size!==baseline.targets)throw Error("incomplete target coverage");
 return {radius:baseline.B,count:selected.size,residuals:audits.length,elliptic_links:audits.reduce((n,q)=>n+q.elliptic_links,0),affine_steps:audits.reduce((n,q)=>n+q.affine_additions+q.affine_doublings,0)};
}
module.exports={verify,verifyRadius,verifyCurveChain};
if(require.main===module){
 const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 const roots=JSON.parse(fs.readFileSync(path.join(__dirname,"proth-simultaneous.json"),"utf8"));
 console.log(JSON.stringify(verifyRadius(data,roots.find(v=>v.B===data[0].root.B))));
}
