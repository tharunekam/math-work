function nonagonExtension() {
  const p=1000099, root=786834;
  const mod = a => (a%p+p)%p;
  const scalarPow = (a,n) => {
    let v=1;
    while(n){if(n%2)v=v*a%p;a=a*a%p;n=Math.floor(n/2)}
    return v;
  };
  for(let d=2;d*d<=p;d++)if(p%d===0)throw Error("modulus composite");
  if(p%4!==3 || scalarPow(root,9)!==1 || scalarPow(root,3)===1)throw Error("root order");
  const pack=(a,b)=>mod(a)+p*mod(b);
  const plus=(x,y)=>pack(x%p+y%p,Math.floor(x/p)+Math.floor(y/p));
  const minus=(x,y)=>pack(x%p-y%p,Math.floor(x/p)-Math.floor(y/p));
  const mul=(x,y)=>{
    const a=x%p,b=Math.floor(x/p),c=y%p,d=Math.floor(y/p);
    return pack(a*c-b*d,a*d+b*c);
  };
  const half=(p+1)/2;
  const pow=Array.from({length:9},(_,i)=>scalarPow(root,i));
  const tr=pow.map((z,i)=>mod(z+pow[(9-i)%9]));
  const old=tr.slice(1,5).map(x=>mod(2-x));
  if(new Set(old).size!==4||old.includes(1)||old.includes(0))throw Error("old chords");
  const roots = new Set();
  for(const T of tr.slice(0,5))for(const v of old){
    const delta=mod(T*T-4*(1-v));
    const square=scalarPow(delta,(p+1)/4);
    const r=square*square%p===delta?square:pack(0,square);
    if(mul(r,r)!==delta)throw Error("quadratic square");
    for(const t of [mul(plus(T,r),half),mul(minus(T,r),half)]){
      if(plus(minus(mul(t,t),mul(T,t)),mod(1-v))!==0)throw Error("quadratic root");
      roots.add(t);
    }
  }
  if(roots.has(0))throw Error("center collapse");
  const point=(t,j,tag)=>({x:mul(t,pow[j]),y:mul(t,pow[(9-j)%9]),tag});
  const host=pow.map((_,i)=>point(1,i,"host"+i));
  const distance=(a,b)=>mul(minus(a.x,b.x),minus(a.y,b.y));
  const points=[point(0,0,"center")];
  for(let j=0;j<9;j++)for(const t of roots)if(t!==1)points.push(point(t,j,j+"@"+t));
  const key=a=>a.x+":"+a.y;
  if(new Set([...host,...points].map(key)).size!==host.length+points.length)throw Error("duplicate image");
  const union=(u,v)=>[...new Set([...u,...v])];
  const palettes=points.map(x=>union(old,host.map(y=>distance(x,y))));
  const viable=points.map((_,i)=>i).filter(i=>palettes[i].length<=8);
  const pair=points.map(x=>points.map(y=>distance(x,y)));
  const counts={};let maximum=0,example=[];
  function extend(picked,allowed,palette){
    if(picked.length&&picked.some(i=>i!==0)){
      counts[picked.length]=(counts[picked.length]||0)+1;
      if(9+picked.length>maximum){maximum=9+picked.length;example=picked.map(i=>points[i].tag)}
    }
    for(let i=0;i<allowed.length;i++){
      const a=allowed[i];
      const S=union(union(palette,palettes[a]),picked.map(b=>pair[a][b]));
      if(S.length>8)continue;
      const next=allowed.slice(i+1).filter(b=>union(union(S,palettes[b]),[pair[a][b]]).length<=8);
      extend([...picked,a],next,S);
    }
  }
  extend([],viable,old);
  return {p,root,axial_roots:roots.size,candidates:points.length,viable:viable.length,counts,maximum,example};
}
const result=nonagonExtension();
if(result.maximum!==12||result.axial_roots!==34)throw Error("unexpected maximum");
console.log(JSON.stringify(result));
