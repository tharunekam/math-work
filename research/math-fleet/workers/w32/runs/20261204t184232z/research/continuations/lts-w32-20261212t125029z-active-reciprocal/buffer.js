function bufferExperiment(){
 const N=([x,y])=>x*x+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],conj=([x,y])=>[x,-y],abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 const factor=q=>{let fs=[];for(let d=2n;d*d<=q;d=d===2n?3n:d+2n){if(q%d)continue;q/=d;if(d%4n!==1n||q%d===0n)return null;fs.push(d)}if(q>1n){if(q%4n!==1n)return null;fs.push(q)}return fs};
 const seeds=[[1n,2n],[3n,2n],[1n,4n],[5n,2n],[1n,6n],[5n,4n]],rows=[];
 function getWords(h,cap){let a=[1n,0n],ww=[[1n,0n]];for(let z of seeds.slice(0,h)){a=mul(a,z);ww=ww.flatMap(w=>[mul(w,z),mul(w,conj(z))]);}a=a.map(abs);let W=[a],seen=new Set([N(a)]);for(let w of ww){let u=mul([1n,1n],w);for(let j=0;j<4;j++,u=mul(u,[0n,1n])){let b=[a[0]+u[0],a[1]+u[1]],q=N(b);if(b[0]<=0n||b[1]===0n||seen.has(q)||!factor(q))continue;seen.add(q);W.push(b);if(W.length===cap)return W;}}return W;}
 function palette(W,gamma,ps){let L=new Set(),same=new Set(),cross=new Set();let v=W.map(b=>mul(gamma,b)),Z=[...v,...v.map(conj)],m=W.length;
 let M=1n;for(let z of Z)M=M/gcd(M,N(z))*N(z);let A=Z.map(([x,y])=>[x*(M/N([x,y])),-y*(M/N([x,y]))]);
 let g=0n;for(let i=0;i<2*m;i++)for(let j=0;j<2*m;j++){let [x,y]=A[i],[u,v]=A[j],l=(x+u)**2n+(y+v)**2n;let isSame=(i<m)===(j<m);for(let p of ps)if((l%p===0n)!==isSame)throw Error("buffer support");L.add(l);(isSame?same:cross).add(l);g=gcd(g,l)}
 if(g!==2n||L.size!==same.size+cross.size)throw Error("gcd/support");if(new Set(Z.map(z=>z.join(","))).size!==2*m||Z.some(z=>Z.some(w=>w[0]===-z[0]&&w[1]===-z[1])))throw Error("disjoint");
 return {n:2*m,K:L.size,same:same.size,cross:cross.size,crossMax:m*(m+1)/2,gcd:String(g),periodDigits:String(M).length,minNorm:String(Z.reduce((m,z)=>N(z)<m?N(z):m,N(Z[0]))),bufferNorm:String(N(gamma)),bufferPrimes:ps.map(String)};
 }
 for(let h of [2,3,4,5,6])for(let cap of [12,32]){let W=getWords(h,cap);if(rows.some(r=>r.h===h&&r.m===W.length))continue;let used=new Set(W.flatMap(z=>factor(N(z))));let candidates=[];for(let x=1n;x<=100n&&candidates.length<6;x+=2n)for(let y=2n;y<=100n&&candidates.length<6;y+=2n){let p=N([x,y]),fs=factor(p);if(fs?.length===1&&fs[0]===p&&!used.has(p)){used.add(p);candidates.push([x,y])}}
 let gamma=[1n,0n],ps=[];for(let z of candidates){gamma=mul(gamma,z);ps.push(N(z));if([1,3,6].includes(ps.length))rows.push({h,m:W.length,...palette(W,gamma,ps)});}
 }
 return {rows,edges:rows.reduce((a,r)=>a+r.n*r.n,0),allCrossMax:rows.every(r=>r.cross===r.crossMax)};
}
console.log(JSON.stringify(bufferExperiment(),null,2));
