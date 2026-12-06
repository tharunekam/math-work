/* Exact finite regression for DiagonalFreeGapSpectrum.md. Run with Node. */
function verify() {
  let seed=0x48d1a9, counts={rows:0,configs:0,nonempty:0,highModulus:0,labels:0,projectionChecks:0,capacityCells:0,quadraticChecks:0,characterChecks:0};
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const mod=(x,q)=>((x%q)+q)%q;
  function triples(a){const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let v=a[i]+a[j]+a[k];if(s.has(v))return null;s.add(v)}return s}
  function row(n){let a=[0];while(a.length<n){let x=a[a.length-1]+1+rand(50);while(!triples([...a,x]))x++;a.push(x)}return a}
  function add(m,k,v=1){m.set(k,(m.get(k)||0)+v)}
  const sum=m=>[...m.values()].reduce((a,b)=>a+b,0);
  function mapFor(H,q,blocks) {
    if(!blocks)return {R:q,d:1,pi:x=>mod(x,q),plus:(x,y)=>mod(x+y,q),minus:(x,y)=>mod(x-y,q),chars:q%2===0?[x=>x%2?-1:1]:[]};
    let rad=blocks.map(([l,k])=>2**k),stride=rad.map((_,i)=>rad.slice(0,i).reduce((a,b)=>a*b,1));
    let R=rad.reduce((a,b)=>a*b,1);
    const decode=(x,i)=>Math.floor(x/stride[i])%rad[i];
    const combine=(x,y,s)=>rad.reduce((z,r,i)=>z+stride[i]*mod(decode(x,i)+s*decode(y,i),r),0);
    return {R,d:3**blocks.length,pi:x=>blocks.reduce((z,[l,k],i)=>z+stride[i]*mod(Math.floor(x/2**l),2**k),0),plus:(x,y)=>combine(x,y,1),minus:(x,y)=>combine(x,y,-1),chars:rad.map((_,i)=>x=>decode(x,i)%2?-1:1),near:(x,y)=>rad.every((r,i)=>[0,1,r-1].includes(mod(decode(x,i)-decode(y,i),r)))};
  }
  function check(a,H,map,groups) {
    const P=a.filter(x=>x<H),p=P.length,{R,d,pi,plus,minus,chars}=map,C=d*(Math.floor(3*H/R)+1);
    if(!p)return;
    const u=new Map(),tot=new Map(),labels=new Set();for(const x of P)add(u,pi(x));
    let square=0, mass=0;counts.configs++;if(R>H**(2/3))counts.highModulus++;
    for(const late of groups){
      const bins=new Map();for(const x of late){const b=Math.floor(x/H);if(!bins.has(b))bins.set(b,[]);bins.get(b).push(x)}
      const diff=new Map(),g=new Map(),vs=[];
      for(const B of bins.values()){
        const v=new Map();for(const y of B)add(v,pi(y));vs.push(v);
        for(const y of B)for(const z of B)if(y!==z){
          const r=minus(pi(y),pi(z));add(diff,r);
          for(const x of P){
            let w=x+y-z;if(w < -H || w>=2*H || labels.has(w))throw Error("signed label collision");
            labels.add(w);counts.labels++;
            let s=plus(pi(x),r),actual=pi(w);
            if(map.near?!map.near(s,actual):s!==actual)throw Error("carry");
            counts.projectionChecks++;add(g,s);
          }
        }
      }
      const conv=new Map();for(const [r,v] of diff)for(const [s,w] of u)add(conv,plus(r,s),v*w);
      if(sum(g)!==p*sum(diff)||g.size!==conv.size||[...g].some(([r,v])=>conv.get(r)!==v))throw Error("convolution");
      for(const [r,v] of g){add(tot,r,v);square+=v*v;mass+=v}
      for(const chi of chars){
        const hat=m=>[...m].reduce((a,[r,v])=>a+chi(r)*v,0);
        const expect=vs.reduce((s,v)=>s+hat(v)**2,0)-late.length;
        if(hat(diff)!==expect||hat(g)!==hat(u)*expect)throw Error("off diagonal Fourier");
        counts.characterChecks++;
      }
    }
    for(const v of tot.values()){if(v>C)throw Error("capacity");counts.capacityCells++}
    if(square>C*mass||mass>R*C||square>R*C*C)throw Error("quadratic capacity");counts.quadraticChecks++;
    if(labels.size)counts.nonempty++;
  }
  const rows=[[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]];
  for(let i=0;i<28;i++)rows.push(row(12+rand(7)));
  for(const a of rows){if(!triples(a))throw Error("input");counts.rows++;
    for(let e=2;2**e<=a[a.length-1]*2;e++){
      const H=2**e,late=a.filter(x=>x>=H);if(late.length<2)continue;
      const groups=[[],[],[]];for(let i=0;i<late.length;i++)groups[Math.min(2,Math.floor(3*i/late.length))].push(late[i]);
      for(const q of new Set([1,2,3,Math.min(H,Math.floor(H**(2/3))+1),H-1,H,1+rand(H)]))check(a,H,mapFor(H,q),groups);
      for(let t=0;t<5;t++){let blocks=[];for(let i=0;i<e;){if(rand(3)===0){i++;continue}let start=i;while(i<e&&rand(4)!==0)i++;if(i===start)i++;blocks.push([start,i-start]);i++}if(blocks.length)check(a,H,mapFor(H,0,blocks),groups)}
    }
  }
  return counts;
}
console.log(JSON.stringify(verify()));
