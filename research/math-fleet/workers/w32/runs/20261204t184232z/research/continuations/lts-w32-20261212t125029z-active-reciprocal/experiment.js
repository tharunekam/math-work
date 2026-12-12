function experiment(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b;
const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
const seed=[[1n,2n],[3n,2n],[1n,4n],[5n,2n],[1n,6n],[5n,4n],[7n,2n],[5n,6n]];
function squarefreeSplit(q){if(q<=1n)return false;for(let p=2n;p*p<=q;p+=(p===2n?1n:2n)){if(q%p===0n){if(p%4n!==1n)return false;q/=p;if(q%p===0n)return false;}}return q===1n||q%4n===1n;}
function palette(words){
 const W=words.flatMap(([x,y])=>[[x,y],[x,-y]]);
 const M=W.reduce((m,z)=>m/gcd(m,norm(z))*norm(z),1n);
 const A=W.map(([x,y])=>{const f=M/norm([x,y]);return [f*x,-f*y]});
 const labels=new Set();let g=0n, maxN=0n;const pin=new Set(), pinCounts=new Map();
 for(let i=0;i<A.length;i++){const [x,y]=A[i];let rr=norm(A[i]);if(rr>maxN)maxN=rr;
 for(const [u,v] of A){const l=(x+u)**2n+(y+v)**2n;labels.add(l);g=gcd(g,l);if(i===0){pin.add(l);pinCounts.set(l,(pinCounts.get(l)||0)+1)}}}
 if(g!==2n)throw Error("nonprimitive after /2: "+g);
 if(maxN>=M*M)throw Error("not subperiod");
 if(new Set(W.map(z=>z.join(","))).size!==W.length||W.some(([x,y])=>x<=0n||y===0n))throw Error("disjointness");
 return {n:W.length,K:labels.size,pinned:pin.size,maxFiber:Math.max(...pinCounts.values()),gcd:String(g),periodDigits:String(M).length,minNorm:String(M*M/maxN),rawRadius2Ratio:"1/"+String(M*M/maxN),normalizedRadius2Ratio:"1/"+String(2n*M*M/maxN)};
}
const rows=[];for(let h=2;h<=8;h++){let a=[1n,0n],words=[[1n,0n]];for(const z of seed.slice(0,h)){a=mul(a,z);words=words.flatMap(w=>[mul(w,z),mul(w,[z[0],-z[1]])]);}
 if(a[0]<0n)a=a.map(x=>-x);if(a[1]<0n)a=[a[0],-a[1]];
 const P=norm(a);let W=[a],seen=new Set([P]);for(const w of words){let u=mul([1n,1n],w);for(let j=0;j<4;j++,u=mul(u,[0n,1n])){let b=[a[0]+u[0],a[1]+u[1]],q=norm(b);if(b[0]<=0n||b[1]===0n||seen.has(q)||!squarefreeSplit(q))continue; if(norm([b[0]-a[0],b[1]-a[1]])!==2n*P)throw Error("shell");seen.add(q);W.push(b);}}
 for(const limit of [12,32,64,128]){let w=W.slice(0,limit);if(w.length<2||rows.some(r=>r.h===h&&r.construct.n===2*w.length))continue;
 const construct=palette(w);const control=[];for(let mode=0;mode<3;mode++){let c=w.map(([x,y],i)=>i===0||((i* (mode+2)+mode)%5)<2?[x,y]:[abs(y),x]);try{control.push(palette(c))}catch(e){control.push({excluded:String(e)})}}
 if(construct.maxFiber<w.length-1)throw Error("lost selected fiber");rows.push({h,P:String(P),construct,control,selected:w.length-1});}}
return {rows,configurations:rows.reduce((a,r)=>a+1+r.control.filter(c=>c.K!==undefined).length,0),edges:rows.reduce((a,r)=>a+r.construct.n**2+r.control.reduce((s,c)=>s+(c.n||0)**2,0),0)};
}
console.log(JSON.stringify(experiment(),null,2));
