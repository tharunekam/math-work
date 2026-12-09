const zero=()=>new Map();
const mon=(i,j,k=1n)=>new Map(k===0n?[]:[[i+","+j,k]]);
const scale=(k,a)=>new Map([...a].map(([e,v])=>[e,k*v]).filter(([,v])=>v!==0n));
const plus=(a,b)=>{const c=new Map(a);for(const [key,v] of b)c.set(key,(c.get(key)||0n)+v);return new Map([...c].filter(([,v])=>v!==0n))};
const mul=(a,b)=>{const c=new Map();for(const [xA,v] of a)for(const [xB,w] of b){const [x,y]=xA.split(",").map(Number),[z,t]=xB.split(",").map(Number),key=(x+z)+","+(y+t);c.set(key,(c.get(key)||0n)+v*w)}return new Map([...c].filter(([,v])=>v!==0n))};
const divide=(a,n)=>{for(const v of a.values())if(v%n!==0n)throw Error("nonintegral Newton coefficient");return new Map([...a].map(([e,v])=>[e,v/n]))};
const choose=(n,k)=>{let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n+1-i)/BigInt(i);return b};
function differencePolynomial(){
  const F=[mon(0,0),zero(),zero(),mon(1,0,10n),zero(),mon(0,1,12n),mon(2,0,5n)];
  const p=[mon(0,0,6n)], sums=[zero()],co=[mon(0,0)];
  for(let n=1;n<=30;n++){
    let a=zero();for(let j=1;j<=Math.min(n-1,6);j++)a=plus(a,mul(F[j],p[n-j]));
    if(n<=6)a=plus(a,scale(BigInt(n),F[n]));
    p.push(scale(-1n,a));
    let v=zero();for(let h=0;h<=n;h++)v=plus(v,scale((n-h)%2===1?-choose(n,h):choose(n,h),mul(p[h],p[n-h])));
    sums.push(v);
    let b=zero();for(let h=1;h<=n;h++)b=plus(b,mul(co[n-h],sums[h]));
    co.push(divide(b,-BigInt(n)));
  }
  return co.reverse();
}
const raw=differencePolynomial().map(e=>Object.fromEntries([...e].map(([k,v])=>[k,v.toString()])));

const D=raw;
const insert=(poly,exps,coefficient)=>{
  const key=exps.join(","),value=(poly.get(key)||0n)+coefficient;
  if(value===0n)poly.delete(key);else poly.set(key,value);
};
const result=new Map(),fst=new Map(),snd=new Map();
for(let n=0;n<D.length;n++)for(const [deg,co] of Object.entries(D[n])){
  const [x,y]=deg.split(",").map(Number);
  for(let r=0;r<=n+1;r++){
    insert(result,[r,n+1-r,x,y],BigInt(co)*choose(n+1,r)*(r%2?-1n:1n));
  }
}
const initial=result.size;
for(const [axis,out] of [[0,fst],[1,snd]]){
  for(let d=31;d>=6;d--)for(const [key,co] of [...result]){
    const v=key.split(",").map(Number);
    if(v[axis]!==d)continue;
    v[axis]-=6;insert(out,v,co);result.delete(key);
    for(const [power,dx,dy,c] of [[3,1,0,10n],[1,0,1,12n],[0,2,0,5n]]){
      const w=v.slice();w[axis]+=power;w[2]+=dx;w[3]+=dy;insert(result,w,-c*co);
    }
  }
}
if(result.size!==0)throw Error("nonzero polynomial remainder");
console.log(JSON.stringify({degree:30,nonzero_coefficients:D.filter(t=>Object.keys(t).length).length,
  expanded_difference_terms:initial,first_cofactor_terms:fst.size,second_cofactor_terms:snd.size,
  remainder_terms:result.size,coefficients:D}));
