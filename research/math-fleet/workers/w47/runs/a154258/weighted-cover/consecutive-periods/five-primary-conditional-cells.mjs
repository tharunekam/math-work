import {readFileSync} from 'node:fs';

function cellBounds(fields) {
  const primes=fields.map(({p,q})=>{
    const modulus=BigInt(p),f=[0n,1n];
    for(let i=2;i<12*q;i++) f.push((f[i-1]+f[i-2])%modulus);
    return {prime:p,q,modulus,f};
  });
  const out=[];
  for(let a=0;a<30;a++) for(let b=0;b<30;b++){
    const level1={},level2=[],peaks3=[];
    for(const {prime,q,modulus,f} of primes) {
      const side=q/5;
      const count=new Map();
      for(let i=0;i<side;i++) for(let j=0;j<side;j++){
        const x=f[(2*a+60*i)%(12*q)],y=f[(2*b+60*j)%(12*q)];
        const v=(x+y*y)%modulus;
        if(q===5) level1[prime]=Number(v);
        else if(q===25) count.set(v,(count.get(v)||0)|(1<<(5*i+j)));
        else count.set(v,1+(count.get(v)||0));
      }
      if(q===25)level2.push([...count.values()]);
      if(q===125)peaks3.push(Math.max(...count.values()));
    }
    function size(mask){
      mask-=(mask>>>1)&0x55555555;
      mask=(mask&0x33333333)+((mask>>>2)&0x33333333);
      return (((mask+(mask>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
    }
    // Each field may remove one class. In an extremal cover a field acting
    // only on singletons can be postponed and charged one site.
    const active=level2.map(groups=>groups.filter(m=>size(m)>1))
      .sort((A,B)=>Math.max(1,...B.map(size))-Math.max(1,...A.map(size)));
    let best=25;
    function branch(i,live,owed) {
      if(i===active.length) {best=Math.min(best,size(live)-owed);return}
      const budget=active.slice(i).reduce((sum,groups)=>
        sum+Math.max(1,...groups.map(m=>size(live&m))),0);
      if(size(live)-owed-budget>=best)return;
      for(const m of active[i])if(size(live&m)>1)branch(i+1,live&~m,owed);
      branch(i+1,live,owed+1);
    }
    branch(0,(1<<25)-1,0);
    best=Math.max(0,best);
    const lb=Math.max(0,25*best-peaks3.reduce((a,b)=>a+b,0));
    out.push({a,b,level1,survive2:best,peaks3,low:lb});
  }
  return out;
}

const catalogue=JSON.parse(readFileSync(new URL('doubled-prime-power-towers.json',import.meta.url),'utf8'));
const fields=catalogue.joint[0].ps.map(s=>{
  const p=BigInt(s),f=[0n,1n];
  for(let i=2;i<=1501;i++) f.push((f[i-1]+f[i-2])%p);
  const q=[1,5,25,125].find(q=>f[12*q]===0n && f[12*q+1]===1n);
  if (!q) throw Error('unclassified five-primary order');
  return {p:s,q};
});
const cells=cellBounds(fields);
console.log(JSON.stringify({fields,cells}));
