const result = (function audit(){
 const mod=(a,p)=>(a%p+p)%p;
 const check=(x,msg)=>{if(!x)throw Error(msg)};
 let counts={fields:0,symmetricSets:0,orbitChecks:0,pairingChecks:0,progressionChecks:0,characterCorrelationChecks:0,spectralChecks:0,graphChecks:0,vertices:0,wedges:0};
 for(const p of [7,13,19,31]){
  counts.fields++;
  const sq=new Set(Array.from({length:p-1},(_,i)=>mod((i+1)**2,p)));
  const chi=x=>mod(x,p)===0?0:sq.has(mod(x,p))?1:-1;
  const w=Array.from({length:p},(_,i)=>i).find(i=>mod(i*i-i+1,p)===0);
  const alpha=Array.from({length:p},(_,i)=>i).find(i=>chi(i)===-1);
  const cycles=[],seen=new Set();
  for(let a=1;a<p;a++)if(!seen.has(a)){const C=[];let x=a;do{C.push(x);seen.add(x);x=mod(w*x,p)}while(x!==a);check(C.length===6,"cycle");cycles.push(C);}
  for(let x=0;x<p;x++)for(let y=0;y<p;y++){let sum=0;for(let z=0;z<p;z++)sum+=chi(x-z)*chi(y-z);check(sum===(x===y?p-1:-1),"correlation");counts.characterCorrelationChecks++;}
  function capacity(D, count=true){
   const diff=new Set();let directed=0;for(const x of D)for(const y of D){const t=mod(x-y,p);diff.add(t);if(t&&chi(-t)===1)directed++;}
   const bad=a=>diff.has(mod(-a*a,p));let B=0;for(const t of diff)if(t&&chi(-t)===1)B++;
   let pairs=[],cost=0;
   for(const C of cycles){const good=C.map(a=>!bad(a));const n=good.filter(Boolean).length;check([0,2,4,6].includes(n),"antipodal");
    let best=[];
    for(let mask=0;mask<64;mask++){const used=new Set(),L=[];let ok=true;for(let i=0;i<6;i++)if(mask>>i&1){let j=(i+1)%6;if(!good[i]||!good[j]||used.has(i)||used.has(j)){ok=false;break}used.add(i);used.add(j);L.push([C[i],C[j]])}if(ok&&L.length>best.length)best=L;}
    check(best.length===(n===6?3:n===4?2:0),"exact matching");pairs.push(...best);cost+=6-2*best.length;if(count)counts.orbitChecks++;
   }
   check(cost<=3*B,"capacity");check(directed<=B*D.length,"square difference counts");
   if(p%4===1&&D.length){const r=D.length,t=r-1-2*B; if(t>0)check(p*t*t<=(p-r)**2,"spectral bound");if(count)counts.spectralChecks++;}
   if(count)counts.pairingChecks++;return {B,pairs};
  }
  for(let mask=0;mask<2**((p+1)/2);mask++){const D=[];if(mask&1)D.push(0);for(let i=1;i<=(p-1)/2;i++)if(mask>>i&1)D.push(i,p-i);capacity(D);counts.symmetricSets++;}
  for(let d=1;d<=p;d++){let D=Array.from({length:d},(_,i)=>mod((2*i-d+1)*((p+1)/2),p));let a=capacity(D,false),D2=D.map(x=>mod(alpha*x,p)),b=capacity(D2,false);check(Math.min(a.B,b.B)<=d-1,"progression scaling");if(b.B<a.B){a=b;D=D2}check(2*a.pairs.length>=p-1-3*(d-1),"progression capacity");counts.progressionChecks++;
   for(let k=2;k<=2*a.pairs.length;k+=2){if(k<4)continue;const pairs=a.pairs.slice(0,k/2),labels=[0,...pairs.flat()],Dset=new Set(D),verts=[];for(const x of labels)for(let y=0;y<p;y++)if(x!==0||!Dset.has(y))verts.push([x,y]);const ids=new Map(verts.map(([x,y],i)=>[x*p+y,i]));const adj=verts.map(()=>new Set());const edge=(i,j,add)=>{check(i!==undefined&&j!==undefined&&i!==j,"edge endpoints");check(adj[i].has(j)!==add,"edge operation");if(add){adj[i].add(j);adj[j].add(i)}else{adj[i].delete(j);adj[j].delete(i)}};for(let i=0;i<verts.length;i++){let [x,y]=verts[i];for(const z of labels)if(z!==x){let j=ids.get(z*p+mod(x*z-y,p));if(j!==undefined&&i<j)edge(i,j,true);}}
    for(const x of labels.slice(1))for(const z of D)edge(ids.get(x*p+mod(-z,p)),ids.get(x*p+mod(x*x+z,p)),true);
    for(const [x,y] of pairs)for(const z of D)edge(ids.get(x*p+mod(x*x+z,p)),ids.get(y*p+mod(y*y-z,p)),false);
    check(verts.length===(k+1)*p-d,"order");let seenW=new Set();for(const ns of adj){check(ns.size===k,"degree");const L=[...ns];for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){let a=Math.min(L[i],L[j]),b=Math.max(L[i],L[j]),key=a*verts.length+b;check(!seenW.has(key),"C4");seenW.add(key);counts.wedges++;}}counts.graphChecks++;counts.vertices+=verts.length;
   }
  }
 }
 return counts;
})();
console.log(JSON.stringify(result,null,2));
