export function search(t, h, extra, maxPrime=1000) {
  const prime=n=>n>1&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).every(q=>n%q!==0);
  const mod=(v,p)=>(v%p+p)%p;
  const pow=(x,n,p)=>{let y=1;while(n){if(n%2)y=y*x%p;x=x*x%p;n=Math.floor(n/2)}return y};
  const records=[];
  for(let p=t+1;p<=maxPrime;p+=t) {
    if(!prime(p))continue;
    let g=2;for(;g<p;g++){if(pow(g,t,p)===1&&Array.from({length:t-1},(_,i)=>i+1).every(i=>pow(g,i,p)!==1))break;}
    if(g===p)throw Error('no root');
    const points=Array.from({length:t},(_,j)=>[pow(g,j,p),pow(g,t-j,p)]);
    const roots=new Set(points.map(([u])=>u)),old=new Set(points.slice(1,1+Math.floor(t/2)).map(([u,v])=>mod(2-u-v,p)));
    if(old.size!==Math.floor(t/2)||old.has(0))continue;
    let largest=0,qty=0;
    for(const d of old)for(let x=0;x<p;x++) {
      if(x===1)continue;
      const y=(1+d*pow(mod(x-1,p),p-2,p))%p;
      if((x===0&&y===0)||roots.has(x)&&x*y%p===1) continue;
      let hits=0;const count=new Map();for(const [u,v] of points){const label=mod(1+x*y-x*v-y*u,p);if(old.has(label))hits++;else count.set(label,1+(count.get(label)||0));}
      const capacity=hits+[...count.values()].sort((a,b)=>b-a).slice(0,extra).reduce((a,b)=>a+b,0);
      largest=Math.max(capacity,largest);qty++;
    }
    records.push({p,g,largest,candidates:qty});
    if(largest<h)return {t,h,extra,first:records[records.length-1],tried:records};
  }
  return {t,h,extra,tried:records,first:null}
}

if(typeof process!=="undefined"&&process.argv[1]?.endsWith("verify_near_full_modular.mjs")){const t=Number(process.argv[2]),h=4*Math.floor(t/4);console.log(JSON.stringify(search(t,h,h/4,2500),null,2));}
