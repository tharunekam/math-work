// Work modulo a prime only to choose independence witnesses; all archived identities
// are rederived and checked over the integers by the separate signed elimination.
export function modular(width) {
  const p=65521, rows=new Map;
  const md=z=>{const v=z%p;return v<0?v+p:v};
  function inv(x){let y=1,h=p-2;while(h){if(h&1)y=y*x%p;x=x*x%p;h>>=1}return y}
  function reduce(v){const x=v.map(z=>md(typeof z==="bigint"?Number(z%65521n):z));for(let i=0;i<width;i++)if(x[i]&&rows.has(i)){let q=x[i],a=rows.get(i);for(let j=i;j<width;j++)x[j]=md(x[j]-q*a[j]);}return x}
  function insert(v){const a=reduce(v),i=a.findIndex(z=>z!==0);if(i<0)return false;const t=inv(a[i]);rows.set(i,a.map(z=>z*t%p));return true}
  return {insert,contains:v=>reduce(v).every(z=>z===0),rank:()=>rows.size};
}
export function exact(width,gcd) {
  const basis=new Map, original=[];
  function reduce(z,rep){for(let i=0;i<width;i++)if(z[i]!==0n&&basis.has(i)){
    const[b,r]=basis.get(i),h=gcd(z[i],b[i]),s=b[i]/h,t=z[i]/h;
    for(let j=i;j<width;j++)z[j]=s*z[j]-t*b[j];
    for(const[j,c]of rep)rep.set(j,c*s);
    for(const[j,c]of r){const n=(rep.get(j)||0n)-t*c;if(n)rep.set(j,n);else rep.delete(j)}
    let g=0n;for(const c of rep.values())g=gcd(g,c);
    if(g>1n){for(let j=i;j<width;j++)g=gcd(g,z[j]);if(g>1n){for(let j=i;j<width;j++)z[j]/=g;for(const[j,c]of rep)rep.set(j,c/g)}}
  }return [z,rep]}
  function insert(v,source){const id=original.length,[z,rep]=reduce([...v],new Map([[id,1n]]));const i=z.findIndex(x=>x!==0n);if(i<0)return false;original.push(source);basis.set(i,[z,rep]);return true}
  function solve(v){const[z,rep]=reduce([...v],new Map([[-1,1n]]));if(z.some(n=>n!==0n)||!rep.get(-1))throw Error("nonzero exact remainder");let scale=rep.get(-1);rep.delete(-1);const sign=scale<0n?-1n:1n;return {scale:(sign*scale).toString(),combination:[...rep].sort((a,b)=>a[0]-b[0]).map(([id,c])=>[...original[id],(-sign*c).toString()])}}
  return {insert,solve};
}
