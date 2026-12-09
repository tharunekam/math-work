function nestedCatalogue(limit, parent) {
 const gcd=(a,b)=>{while(b){const n=a%b;a=b;b=n;}return a;};
 const inv=(a,m)=>{let b=m,x=1,y=0;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}if(a!==1)throw Error('gcd');return (x%m+m)%m;};
 const masks=Array.from(parent.slice(parent.lastIndexOf('def H2 : Prop :=')).matchAll(/\((\d+),(\d+)\)/g),z=>{
  const q=Number(z[1]),b=BigInt(z[2]);const allowed=Array.from({length:q},(_,k)=>Boolean((b>>BigInt((278460*k+1)%q))&1n));return [q,allowed,allowed.filter(Boolean).length];
 });
 const cache=new Map(), byM=new Map();
 for(let s=1;s<=limit;s++)for(let t=1;t<=limit;t++){
  const d=5*s*t-1;let info=cache.get(d);
  if(info===undefined){
   const g=gcd(278460,d),m=d/g,uc=inv(278460/g,m);
   const cur=masks.filter(([q])=>m%q===0);
   info=[g,m,uc,cur];cache.set(d,info);
  }
  const [g,m,uc,cur]=info;
  if((5*t+1)%g)continue;
  const r=(((-((5*t+1)/g)*uc)%m)+m)%m;
  if(cur.some(([q,ok])=>!ok[r%q]))continue;
  let curM=byM.get(m);if(!curM){curM={m,rows:new Map(),boost:cur.reduce((b,[q,,n])=>b*q/n,1)};byM.set(m,curM);}
  if(!curM.rows.has(r))curM.rows.set(r,[s,d]);
 }
 const sorted=[...byM.values()].sort((a,b)=>b.boost*b.rows.size/b.m-a.boost*a.rows.size/a.m||a.m-b.m);
 return sorted;
}
function testCatalogue(k,catalogue){
 for(let j=0;j<catalogue.length;j++){const {m,rows}=catalogue[j], w=rows.get(k%m);if(w)return [j,...w];}
 return null;
}
export {nestedCatalogue,testCatalogue};
