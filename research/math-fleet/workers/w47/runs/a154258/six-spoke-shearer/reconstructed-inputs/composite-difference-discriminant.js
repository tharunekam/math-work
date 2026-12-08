"use strict";
function makePolynomials(n){
 const bits=n.toString(2).length;
 function mul(a,b){
  if(!a.length||!b.length)return [];
  const len=a.length+b.length-1;
  if(Math.min(a.length,b.length)<=14||a.length*b.length<2000){
   const c=Array(len).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c.map(x=>x%n);
  }
  const width=Math.ceil((2*bits+Math.ceil(Math.log2(Math.min(a.length,b.length)))+1)/4);
  function pack(v){return BigInt("0x"+v.map(x=>x.toString(16).padStart(width,"0")).reverse().join(""));}
  const hex=(pack(a)*pack(b)).toString(16),c=Array(len).fill(0n);
  for(let j=0,end=hex.length;end>0;j++,end-=width)c[j]=BigInt("0x"+hex.slice(Math.max(0,end-width),end))%n;
  return c;
 }
 function sub(a,b){return (a-b+n)%n;}
 function remainder(f,g){
  if(f.length<g.length)return f;
  if(g.length<40){const r=f.slice();for(let i=r.length-1;i>=g.length-1;i--){const t=r[i];for(let j=0;j<g.length-1;j++){const k=i-g.length+1+j;r[k]=sub(r[k],t*g[j]%n);}}return r.slice(0,g.length-1);}
  const k=f.length-g.length+1,rev=g.slice().reverse();let inv=[1n];
  while(inv.length<k){const m=Math.min(2*inv.length,k),z=mul(rev.slice(0,m),inv).slice(0,m);while(z.length<m)z.push(0n);
   z[0]=sub(2n,z[0]);for(let j=1;j<m;j++)z[j]=sub(0n,z[j]);inv=mul(inv,z).slice(0,m);}
  const quotient=mul(f.slice(-k).reverse(),inv).slice(0,k).reverse(),product=mul(quotient,g);
  return Array.from({length:g.length-1},(_,i)=>sub(f[i]||0n,product[i]||0n));
 }
 function tree(points){const levels=[points.map(x=>[x?n-x:0n,1n])];while(levels[levels.length-1].length>1){const last=levels[levels.length-1],next=[];for(let i=0;i<last.length;i+=2)next.push(i+1===last.length?last[i]:mul(last[i],last[i+1]));levels.push(next);}return levels;}
 function evaluate(poly,levels){let vals=[remainder(poly,levels[levels.length-1][0])];for(let lev=levels.length-2;lev>=0;lev--){const children=levels[lev];vals=children.map((g,i)=>remainder(vals[i>>1],g));}return vals.map(p=>p[0]||0n);}
 return {mul,remainder,tree,evaluate};
}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;}
function certifySeparation(n,diff){
 const vals=new Map([[0n,0n]]);for(const a of [...diff.A,...diff.B]){const s=a*a%n;
  if(vals.has(s)&&vals.get(s)!==a){const v=vals.get(s),g=gcd(v>a?v-a:a-v,n);if(g<=1n||g>=n)throw Error("square collision isolation");return {factor:g,method:"difference-square"};}
  vals.set(s,a);}
 const v=[...vals.keys()],P=makePolynomials(n),levels=P.tree(v),poly=levels[levels.length-1][0],deriv=poly.slice(1).map((a,i)=>a*BigInt(i+1)%n),ev=P.evaluate(deriv,levels);
 const selections=[...new Set([0,1,v.length-1,Math.floor(v.length/2),Math.floor(v.length/3),Math.floor(v.length/7)])];
 for(const i of selections){let z=1n;for(let j=0;j<v.length;j++)if(i!==j)z=z*((v[i]-v[j]+n)%n)%n;if(z!==ev[i])throw Error("independent direct derivative");}
 let product=1n;for(const e of ev)product=product*e%n;
 if(gcd(product,n)===1n)return {classes:v.length,discriminant_product:String(product),direct_indices:selections,gcd:"1"};
 for(let i=0;i<v.length;i++)if(gcd(ev[i],n)>1n){for(let j=0;j<v.length;j++)if(i!==j){const z=gcd(v[i]>v[j]?v[i]-v[j]:v[j]-v[i],n);if(z>1n&&z<n)return {factor:z,method:"derivative-leaf",positions:[i,j]};}}
 throw Error("nonunit with no factor");
}
module.exports={makePolynomials,certifySeparation};
