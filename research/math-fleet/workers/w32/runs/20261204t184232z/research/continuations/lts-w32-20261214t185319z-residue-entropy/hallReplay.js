function hallReplay(rows){
 let edges=0,assignments=0,incidences=0,full=0,short=0;
 const assert=(v,m)=>{if(!v)throw Error(m)},norm=(a,b)=>{let x=BigInt(a[1])-BigInt(b[1]),y=BigInt(a[2])-BigInt(b[2]);return ((2n*x-y)**2n+3n*y*y)/4n},gcd=(a,b)=>b?gcd(b,a%b):a;
 for(const r of rows){if(r.skipped)continue;let A=r.pointsA,B=r.pointsB,p=r.ps.map(BigInt),b=p.length,prod=t=>p.reduce((v,q,i)=>t>>i&1?v*q:v,1n);
  assert(new Set([...A,...B].map(a=>a.slice(1).join(","))).size===2*r.n,"disjoint");
  for(let i=0;i<b;i++){let q=p[i],roots=[];for(let t=0n;t<q;t++)if((t*t+t+1n)%q===0n)roots.push(t);assert(roots.length===2,"split");
   const matches=(t,a)=> ((BigInt(a[1])+t*BigInt(a[2]))%q===0n)===Boolean(a[0]>>i&1);
   assert(roots.some(t=>[...A,...B].every(a=>matches(t,a))),"tag");
  }
  let Z=new Set(),g=0n,X=0n,hist=Array(b+1).fill(0);for(const a of A)for(const c of B){let l=norm(a,c);assert(l>0n&&l%prod(a[0]&c[0])===0n,"mixed");Z.add(l);g=gcd(g,l);if(l>X)X=l;hist[p.filter(q=>l%q===0n).length]++;edges++}
  assert(Z.size===r.K&&g===1n&&String(X)===r.X&&hist.join()===r.cov.join(),"palette");
  const supports=[...new Set(A.map(a=>a[0]))];if(X<BigInt(r.minHPlusOne))short++;
  for(let k=0;k<2;k++){let C=k?B:A,O=k?A:B,hit=new Map(),total=0,seen=new Set(),targets=new Set();for(const [d,t] of r.side[k].assignments){assert(!seen.has(d)&&!targets.has(t)&&(d&t)===d,"matching");seen.add(d);targets.add(t);let i=p.findIndex((_,i)=>((t^d)>>i&1)!==0),L=C.filter(a=>a[0]===t);assert(L.length===r.quota&&L.every(a=>L.every(c=>norm(a,c)<prod(t)*p[i])),"diam");
    let pin=O.find(a=>(a[0]&t)===d);assert(!!pin,"pin");let S=new Set(L.map(a=>norm(a,pin)));assert(S.size===L.length,"injective");for(const l of S){assert(l%prod(d)===0n&&Z.has(l),"label");hit.set(l,(hit.get(l)||0)+1);incidences++}total+=S.size;assignments++}
    assert(hit.size===r.side[k].distinct&&total===r.side[k].total&&Math.max(...hit.values())===r.side[k].maxActual&&total<=r.q*hit.size,"capacity");assert(targets.size===supports.length,"full");
  }
  full++;
 }
 return {configurations:full,short,edges,assignments,incidences};
}
console.log(JSON.stringify(hallReplay(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
