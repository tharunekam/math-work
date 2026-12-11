function experiment(){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const grid=q=>Array.from({length:q*q},(_,i)=>[Math.floor(i/q),i%q]);
 const bin=grid(2),ter=grid(3);
 function table(S){let r=new Map(),t=new Map();for(const a of S)for(const b of S){let k=[a[0]-b[0],a[1]-b[1]].join(",");r.set(k,(r.get(k)||0)+1)}for(const [k,c] of r){let [x,y]=k.split(",").map(Number),s=x*x+y*y,u=x+y;if(!t.has(s))t.set(s,new Map());let z=t.get(s);z.set(u,Math.max(z.get(u)||0,c))}return Object.fromEntries([...t].map(([s,z])=>[s,[...z.values()].reduce((a,b)=>a+b,0)]))}
 function test(ms,S,mask,name){
  let m=ms.map(BigInt),g=m.length,Q=m.reduce((a,b)=>a*b,1n),w=m.map(x=>Q/x),T=table(S);
  let maxNorm=Math.max(...Object.keys(T).map(Number)),widthU=2*(Math.max(...S.map(p=>p[0]+p[1]))-Math.min(...S.map(p=>p[0]+p[1])));
  for(let i=0;i<g;i++){if(m[i]<=BigInt(maxNorm)||m[i]<=BigInt(widthU))throw Error("digit range");for(let j=0;j<i;j++)if(gcd(m[i],m[j])!==1n)throw Error("coprimality")}
  let P=[{x:0n,y:0n,ds:[],p:0,h:0}];for(let i=0;i<g;i++)P=P.flatMap(a=>S.map(([x,y])=>({x:a.x+w[i]*BigInt(x),y:a.y+w[i]*BigInt(y),ds:[...a.ds,[x,y]],p:a.p^((x+y)&1),h:a.h+(x!==y?1:0)})));
  if(new Set(P.map(a=>`${a.x},${a.y}`)).size!==P.length)throw Error("injectivity");
  let A,B;if(mask==="parity"||mask==="central"){let R=mask==="parity"?P:P.filter(a=>a.h>=Math.floor(g/2)-1&&a.h<=Math.ceil(g/2)+1);A=R.filter(a=>!a.p);B=R.filter(a=>a.p)}
  else{let seed=137;P=P.map(a=>[(seed=(Math.imul(seed,1664525)+1013904223)>>>0),a]).sort((a,b)=>a[0]-b[0]).map(a=>a[1]);let k=Math.floor(P.length/(mask==="quarter"?4:8));A=P.slice(0,k);B=P.slice(k,2*k)}
  let n=Math.min(A.length,B.length);A=A.slice(A.length-n);B=B.slice(B.length-n);if(!n)throw Error("empty "+name+" "+mask);
  let D=new Map(),checks=0,hist=Array(g+1).fill(0),minPin=n,maxPin=0,isBin=S===bin;
  for(const a of A){let pin=new Set();for(const b of B){let x=a.x-b.x,y=a.y-b.y,d=x*x+y*y,cap=2,sig=[],k2=0;if(!d)throw Error("disjoint");pin.add(d);
   for(let i=0;i<g;i++){let dx=a.ds[i][0]-b.ds[i][0],dy=a.ds[i][1]-b.ds[i][1],s=dx*dx+dy*dy;sig.push(s);cap*=T[s];k2+=s===2?1:0;if(d%m[i]!==BigInt(s)*w[i]*w[i]%m[i])throw Error("residue");checks++}
   if(isBin){if(cap!==2*4**(g-k2)*3**k2)throw Error("binary cap");hist[k2]++}
   let key=sig.join(","),old=D.get(d);if(old){if(old.key!==key||old.cap!==cap||++old.count>cap)throw Error("capacity")}else D.set(d,{key,cap,count:1});
  }minPin=Math.min(minPin,pin.size);maxPin=Math.max(maxPin,pin.size)}
  let gg=0n,maxFiber=0,weighted=0,sigs=new Set(),supports=new Set();for(const [d,r] of D){gg=gcd(gg,d);maxFiber=Math.max(maxFiber,r.count);weighted+=r.count/r.cap;sigs.add(r.key);supports.add(r.key.split(",").map(x=>x==="0"?0:1).join(""))}
  let num=null,den=null;if(isBin){num=hist.reduce((s,c,k)=>s+BigInt(c)*4n**BigInt(k)*3n**BigInt(g-k),0n);den=2n*12n**BigInt(g);if(num>BigInt(D.size)*den)throw Error("weighted")}
  let width=w.reduce((a,b)=>a+b*BigInt(Math.max(...S.flat())),0n);return {name,ms,S,mask,n,K:D.size,signatures:sigs.size,supports:supports.size,maxFiber,minPin,maxPin,gcd:String(gg),width:String(width),period:String(Q),edges:n*n,residueChecks:checks,weighted:Number(weighted.toFixed(9)),hist:isBin?hist:null,numerator:num?.toString()??null,denominator:den?.toString()??null}
 }
 let R=[];for(const [name,ms] of [["small",[5,13,17,29,37]],["separated",[101*109,1093*1097,10973*10993,109937*109961*110017]],["AP-blocks",[13,61,109,769*2377,1838761]]])for(const mask of ["parity","central","quarter","eighth"])R.push(test(ms,bin,mask,name));
 for(const ms of [[13,61],[13,61,109],[101*109,1093*1097,10973*10993]])R.push(test(ms,ter,"parity","ternary"));
 const ev=ter.filter(([x,y])=>(x+y)%2===0&&!(x===0&&y===0)&&!(x===2&&y===2)),od=ter.filter(([x,y])=>(x+y)%2===1);
 for(let i=0;i<ev.length;i++)for(let j=0;j<od.length;j++){let S=[[0,0],[2,2],ev[i],...od.filter((_,k)=>k!==j)];for(const ms of [[13,61,109],[101*109,1093*1097,10973*10993]])R.push(test(ms,S,"parity",`six-${i}-${j}`))}
 return {tables:{binary:table(bin),ternary:table(ter)},results:R,edges:R.reduce((a,b)=>a+b.edges,0),residueChecks:R.reduce((a,b)=>a+b.residueChecks,0)}
}
console.log(JSON.stringify(experiment(),null,2));
