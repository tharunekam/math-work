function replay(data){
 let out=[],edges=0;
 for(const c of data.results){
 const mods=c.ms.map(BigInt),Q=mods.reduce((x,y)=>x*y,1n),g=mods.length,L=c.S.length,pts=[];let seed=137;
 for(let j=0;j<L**g;j++){let x=0n,y=0n,h=0,par=0,k=j;for(let i=g-1;i>=0;i--){const [a,z]=c.S[k%L];k=Math.floor(k/L);x+=BigInt(a)*Q/mods[i];y+=BigInt(z)*Q/mods[i];par+=a+z;h+=Number(a!==z)}pts.push({x,y,h,par:par%2,rand:seed=(Math.imul(seed,1664525)+1013904223)>>>0})}
 let A,B;if(["central","parity"].includes(c.mask)){const R=pts.filter(v=>c.mask==="parity"||(v.h>=Math.floor(g/2)-1&&v.h<=Math.ceil(g/2)+1));A=R.filter(v=>v.par===0);B=R.filter(v=>v.par===1);A=A.slice(-c.n);B=B.slice(-c.n)}else{pts.sort((a,b)=>a.rand-b.rand);A=pts.slice(0,c.n);B=pts.slice(c.n,2*c.n)}
 const counts=new Map();let minPin=c.n,maxPin=0;for(const a of A){let pin=new Set();for(const b of B){const D=(a.x-b.x)**2n+(a.y-b.y)**2n;if(D===0n)throw Error("intersection");counts.set(D,(counts.get(D)||0)+1);pin.add(D);edges++}minPin=Math.min(minPin,pin.size);maxPin=Math.max(maxPin,pin.size)}
 let sigs=new Set(),maxFiber=0;const lookup=mods.map(m=>{let t=new Map();for(const a of c.S)for(const b of c.S){let s=(a[0]-b[0])**2+(a[1]-b[1])**2;t.set(BigInt(s)*(Q/m)**2n%m,s)}return t});
 for(const [D,f] of counts){const s=mods.map((m,i)=>lookup[i].get(D%m));if(s.some(v=>v===undefined))throw Error("signature");sigs.add(s.join(","));maxFiber=Math.max(maxFiber,f)}
 if(counts.size!==c.K||maxFiber!==c.maxFiber||sigs.size!==c.signatures||minPin!==c.minPin||maxPin!==c.maxPin)throw Error("mismatch "+c.name+" "+c.mask);
 out.push({name:c.name,mask:c.mask,n:c.n,K:counts.size,maxFiber,minPin,maxPin,signatures:sigs.size})
 }
 return {cases:out.length,edges,results:out};
}
console.log(JSON.stringify(replay(JSON.parse(require('fs').readFileSync(require('path').join(__dirname,'projection-results.json'),'utf8'))),null,2));
