// node alternating-cover.js > alternating-cover.json
function construct(){
 const N=([x,y])=>x*x-x*y+y*y, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u-y*v],dist=(a,b)=>N([a[0]-b[0],a[1]-b[1]]),gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,key=z=>z.join(",");
 const isqrt=x=>{if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}};
 function gen(p){for(let x=0n;x<=2n*isqrt(p)+2n;x++)for(let y=0n;y<=2n*isqrt(p)+2n;y++)if(N([x,y])===p)return [x,y];throw Error("no split generator: "+p)}
 function digest(rows){let h=14695981039346656037n;for(let [l,c]of rows)for(let ch of l+":"+c+";")h=BigInt.asUintN(64,(h^BigInt(ch.charCodeAt(0)))*1099511628211n);return h.toString(16).padStart(16,"0")}
 const families=[
  [[7,13],[19,31]],[[7,13],[31,37]],
  [[7,13],[19,31],[37,43],[61,67]],
  [[7,13],[19,31],[97,103],[109,127]],
  [[7,13],[19,31],[37,43],[61,67],[73,79],[97,103]],
  [[7,13],[19,31],[97,103],[109,127],[1009,1021],[1033,1039]]
 ];
 const results=[],skips=[];
 for(let [fi,blocks]of families.entries()){
  const ps=blocks.flat().map(BigInt),P=ps.reduce((a,b)=>a*b,1n),gs=new Map(ps.map(p=>[p.toString(),gen(p)]));
  let roles=Array(blocks.length),mass=[1n,1n];
  for(let j of blocks.map((_,i)=>i).sort((i,j)=>blocks[j][0]*blocks[j][1]-blocks[i][0]*blocks[i][1])){let c=mass[0]<=mass[1]?0:1;roles[j]=c;mass[c]*=BigInt(blocks[j][0])*BigInt(blocks[j][1])}
  let G=[[],[]],factors=[[],[]];
  for(let c=0;c<2;c++)for(let t=0;t<2;t++){
    let pp=blocks.flatMap((B,j)=>roles[j]===c?B:[B[t]]);
    let g=pp.map(p=>gs.get(String(p))).reduce(mul,[1n,0n]);G[c].push(g);factors[c].push(pp);
    if(N(g)!==pp.map(BigInt).reduce((a,b)=>a*b,1n))throw Error("norm multiplicativity");
  }
  for(let [num,den,cap]of [[2,5,128],[49,100,256]]){
    const R2=P*BigInt(num*num)/BigInt(den*den),C=[];
    for(let c=0;c<2;c++){
      let lists=[];
      for(let t=0;t<2;t++){
        const g=G[c][t],D=N(g),L=Math.min(Number(isqrt(4n*R2/(3n*D))+2n),32);
        let points=[];
        for(let x=-L;x<=L;x++)for(let y=-L;y<=L;y++)if((c===0?x%2===0:Math.abs(x%2)===1)&&y%2===0){let z=mul(g,[BigInt(x),BigInt(y)]);if(N(z)<=R2)points.push({z,x,y,t})}
        points.sort((a,b)=>N(a.z)<N(b.z)?-1:N(a.z)>N(b.z)?1:a.x-b.x||a.y-b.y);lists.push(points);
      }
      C.push(lists);
    }
    const uniq=C.map(l=>new Set(l.flat().map(o=>key(o.z))).size),n=Math.min(cap,...uniq);
    if(n<4){skips.push({fi,num,den,available:uniq});continue}
    let chosen=[];
    for(let c=0;c<2;c++){
      const out=new Map(),put=o=>{if(o&&out.size<n)out.set(key(o.z),o)};
      for(let t=0;t<2;t++)for(let x of c===0?[0,2,4]:[-1,1,3])put(C[c][t].find(o=>o.x===x&&o.y===0));
      let ix=[0,0];
      while(out.size<n){let old=out.size;for(let t=0;t<2;t++)while(ix[t]<C[c][t].length){let o=C[c][t][ix[t]++];if(!out.has(key(o.z))){put(o);break}}if(out.size===old)throw Error("failed trim")}
      chosen.push([...out.values()]);
    }
    let A=chosen[0].map(o=>o.z),B=chosen[1].map(o=>o.z);
    if(new Set([...A,...B].map(key)).size!==2*n)throw Error("overlap");
    let pal=new Map(),g=0n,counts=blocks.map(()=>[0,0,0]);
    for(let a of A)for(let b of B){
      let l=dist(a,b);pal.set(l.toString(),(pal.get(l.toString())??0)+1);g=gcd(g,l);
      for(let [j,J]of blocks.entries()){let p=l%BigInt(J[0])===0n,q=l%BigInt(J[1])===0n;if(!p&&!q)throw Error("missing block");counts[j][p&&q?2:p?0:1]++}
    }
    let labels=[...pal.entries()].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);
    let L=Math.ceil(Math.sqrt(n)*3)+4,C0=[],C1=[];
    for(let x=-L;x<=L;x++)for(let y=-L;y<=L;y++){let z=[BigInt(x),BigInt(y)];(Math.abs((x+y)%2)===0?C0:C1).push(z)}
    const sort=(a,b)=>N(a)<N(b)?-1:N(a)>N(b)?1:key(a).localeCompare(key(b));C0.sort(sort);C1.sort(sort);let ctrl=new Set();for(let a of C0.slice(0,n))for(let b of C1.slice(0,n))ctrl.add(dist(a,b).toString());
    let radius2=[...A,...B].map(N).reduce((a,b)=>a>b?a:b,0n);
    results.push({fi,blocks,roles,period:P.toString(),radius2:radius2.toString(),radiusBudget2:R2.toString(),gen:G.map(l=>l.map(z=>z.map(String))),factors,available:uniq,n,A:A.map(z=>z.map(String)),B:B.map(z=>z.map(String)),K:labels.length,gcd:g.toString(),counts,controlK:ctrl.size,paletteHistogramFNV64:digest(labels)});
  }
 }
 return {results,skips};
}
console.log(JSON.stringify(construct(),null,2));
