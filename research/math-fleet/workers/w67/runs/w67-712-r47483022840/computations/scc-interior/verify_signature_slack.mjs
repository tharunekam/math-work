function circuits(v){const n=v.length,out=[];for(let m=0;m<(1<<n);m++){const a=v.map((v,i)=>i).filter(i=>m&(1<<i));if(a.length!==3&&a.length!==4)continue;let z=null;function go(t){if(z)return;if(t.length===a.length){if([1,2,4].every(b=>t.reduce((w,c,j)=>w+((v[a[j]]&b)?c:0),0)===0))z=t;return;}for(const x of (t.length?[-2,-1,1,2]:[1,2]))go(t.concat(x));}go([]);if(z&&!out.some(k=>k.idx.every(x=>a.includes(x))))out.push({idx:a,z});}return out;}
const sum=(a,f)=>a.reduce((r,x,i)=>r+f(x,i),0n),sq=x=>x*x;
let cases=0,triangles=0,strictAnchor=0,circuitCount=0,strictCircuit=0;
for(let bits=1;bits<128;bits++){
 const labs=Array.from({length:7},(_,i)=>i+1).filter(x=>bits&(1<<(x-1))),n=labs.length,cc=circuits(labs);
 for(const a of [1n,2n])for(const b of [1n,3n])for(const c of [1n,4n])for(const h of [0n,1n,2n,3n]){
  const w=[a,b,c],gi=labs.map(x=>sum(w,(p,j)=>x&(1<<j)?p:0n)),gg=labs.map(x=>labs.map(y=>sum(w,(p,j)=>x&y&(1<<j)?p:0n)));
  const H=gg.map((row,i)=>row.map((g,j)=>3n*g+h*((gi[i]<gi[j]?gi[i]:gi[j])-g)));
  const F=gg.map((row,i)=>row.map((g,j)=>H[i][j]-3n*g)),S=H.map((row,i)=>row.map((v,j)=>H[i][i]+H[j][j]-2n*v));
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   if(S[i][j]<0n||H[i][j]**2n>H[i][i]*H[j][j])throw Error("anchor or metric sign");
   if(i<j&&F[i][j]>0n&&gi[i]!==gi[j])strictAnchor++;
   for(let k=0;k<n;k++){const x=S[i][j],y=S[j][k],z=S[i][k];if(sq(x+y-z)>4n*x*y)throw Error("triangle determinant");triangles++;}
  }
  for(const u of cc){let pos=0n,neg=0n,sg=0n;for(let i=0;i<u.idx.length;i++)for(let j=0;j<i;j++){const x=u.idx[i],y=u.idx[j],v=BigInt(u.z[i]*u.z[j]);if(v>0)pos+=v*F[x][y];else neg-=v*F[x][y];sg+=v*(gi[x]+gi[y]-2n*gg[x][y]);}
   if(sg!==0n||neg>pos)throw Error("circuit charge");circuitCount++;if(neg<pos)strictCircuit++;
  }cases++;
 }
}
console.log(JSON.stringify({cases,triangles,strictAnchor,circuitCount,strictCircuit},null,2));
