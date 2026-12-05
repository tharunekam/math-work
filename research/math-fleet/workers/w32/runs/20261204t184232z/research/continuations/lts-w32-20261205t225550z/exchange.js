const fs=require('fs');
function search(inputs){
 const norm=([x,y])=>x*x+y*y;
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const results=[];
 for(let block=0;block<inputs.length;block++){
  const data=inputs[block],ps=data.blocks.flat().map(BigInt);
  const pts=data.nearest512.map(o=>({tag:o.tag,z:o.xy.map(BigInt)}));
  for(const n of [16,32,64,128]){
   const m=4*n,ids=new Int32Array(m*m),dictionary=new Map();
   for(let i=0;i<m;i++)for(let j=0;j<i;j++){
    const t=norm([pts[i].z[0]-pts[j].z[0],pts[i].z[1]-pts[j].z[1]]);if(t===0n)throw Error("duplicate");
    if(!dictionary.has(t))dictionary.set(t,dictionary.size);
    ids[i*m+j]=ids[j*m+i]=dictionary.get(t);
   }
   const count=(labels)=>{const h=new Int32Array(dictionary.size);let k=0;for(let i=0;i<m;i++)if(labels[i]===1)for(let j=0;j<m;j++)if(labels[j]===2){if(h[ids[i*m+j]]++===0)k++;}return {h,k}};
   let best=Infinity,bestLabels,starts=[];
   for(let mode=0;mode<2;mode++){
    let labels=new Uint8Array(m);
    for(let i=0;i<2*n;i++)labels[i]=mode===0?1+i%2:i<n?1:2;
    let {h,k}=count(labels),initial=k,accepted=0,strict=0;
    let seed=(0x9e3779b9^(block*65537+n*97+mode))>>>0;
    const rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
    const edge=(i,j,delta)=>{const q=ids[i*m+j];const old=h[q];h[q]+=delta;if(h[q]<0)throw Error("hist");if(old===0&&h[q]>0)k++;if(old>0&&h[q]===0)k--};
    const cross=(a,b)=>a+b===3&&a!==0&&b!==0;
    const swap=(x,y)=>{
      const a=labels[x],b=labels[y];
      for(let j=0;j<m;j++)if(j!==x&&j!==y){const c=labels[j];if(cross(a,c))edge(x,j,-1);if(cross(b,c))edge(y,j,-1);}
      labels[x]=b;labels[y]=a;
      for(let j=0;j<m;j++)if(j!==x&&j!==y){const c=labels[j];if(cross(b,c))edge(x,j,1);if(cross(a,c))edge(y,j,1);}
    };
    for(let step=0;step<12000;step++){
     const x=rng()%m,y=rng()%m;if(labels[x]===labels[y])continue;
     const old=k;swap(x,y);
     if(k>old){swap(x,y);if(k!==old)throw Error("rollback")}
     else {accepted++;if(k<old)strict++}
    }
    const chk=count(labels);if(chk.k!==k||chk.h.some((v,i)=>v!==h[i]))throw Error("incremental recount");
    if(k<best){best=k;bestLabels=Array.from(labels)}
    starts.push({mode,initial,final:k,accepted,strict});
   }
   const A=[],B=[];bestLabels.forEach((c,i)=>{if(c===1)A.push(i);if(c===2)B.push(i)});
   if(A.length!==n||B.length!==n)throw Error("size");
   const hist=new Map();let g=0n,X=0n,required=0;
   for(const i of A)for(const j of B){const a=pts[i],b=pts[j],t=norm(a.z)+norm(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);let d=1n,c1=0,c2=0;for(let r=0;r<10;r++)if(a.tag[r]===b.tag[r]){d*=ps[r];if(r<5)c1++;else c2++}if(!c1||!c2||t%d||t<=0n)throw Error("divisor");required++;hist.set(t,(hist.get(t)||0)+1);g=gcd(g,t);if(t>X)X=t}
   if(hist.size!==best||required!==n*n)throw Error("actual palette");
   const grid=[[],[]];for(let x=-n;x<=n;x++)for(let y=-n;y<=n;y++)if(x*x+y*y<=4*n)grid[(x+y+2*n)%2].push([x,y]);
   for(const a of grid)a.sort((v,w)=>v[0]*v[0]+v[1]*v[1]-w[0]*w[0]-w[1]*w[1]||v[0]-w[0]||v[1]-w[1]);
   const gd=new Set();for(const a of grid[0].slice(0,n))for(const b of grid[1].slice(0,n))gd.add((a[0]-b[0])**2+(a[1]-b[1])**2);
   results.push({block:block+1,primeBlocks:data.blocks,n,pool:m,starts,actualPalette:best,gridReference:gd.size,gcd:String(g),maxSquaredNorm:String(X),A,B});
  }
 }
 return results;
}
const inputs=process.argv.slice(2).map(f=>JSON.parse(fs.readFileSync(f,'utf8')));
console.log(JSON.stringify(search(inputs),null,2));
