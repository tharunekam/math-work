function audit(){
 const check=(v,m)=>{if(!v)throw Error(m)};
 let graphs=0,vertices=0,edges=0,wedges=0,repairEdges=0,baseCases=0,bandChecks=0;
 for(const [q,poly] of [[5,0],[7,0],[11,0],[13,0],[17,0],[19,0],[4,7],[8,11],[16,19]]){
  const mod=x=>(x%q+q)%q,neg=poly?x=>x:x=>mod(-x),add=poly?(a,b)=>a^b:(a,b)=>mod(a+b),sub=(a,b)=>add(a,neg(b));
  const mul=poly?(a,b)=>{let t=0;while(b){if(b&1)t^=a;b>>=1;a<<=1;if(a&q)a^=poly}return t}:(a,b)=>mod(a*b);
  const all=Array.from({length:q},(_,i)=>i),nz=all.slice(1),lambda=poly?1:nz.find(t=>!nz.some(a=>mul(a,a)===t));
  const pairs=[],used=new Set();
  for(const a of nz){if(used.has(a))continue;const b=nz.find(b=>mul(a,b)===lambda);check(b!==undefined,"inverse");used.add(a);used.add(b);if(a!==b)pairs.push([a,b]);}
  const orbits=[],seen=new Set();
  for(const a of all){if(seen.has(a))continue;const b=sub(neg(lambda),a);seen.add(a);seen.add(b);orbits.push(a===b?[a]:[a,b]);}
  const one=orbits.find(o=>o.length===1),two=orbits.filter(o=>o.length===2);
  for(let k=2;k<=q-2;k+=2)for(let s=1;2*s<=k&&k+2+2*s<=q;s++){
   const l=k+2+2*s,t=k/2,m=s+1+t;
   const labels=Array(l).fill(-1),mate=Array(l).fill(-1);
   labels[0]=0;mate[0]=m;mate[m]=0;
   const chosen=pairs.slice(0,t);check(chosen.length===t,"pair count");
   for(let j=0;j<t;j++){const a=s+1+j,b=a+t+1;labels[a]=chosen[j][0];labels[b]=chosen[j][1];mate[a]=b;mate[b]=a;}
   const rest=nz.filter(a=>!labels.includes(a));labels[m]=rest.shift();
   for(let j=1;j<=s;j++){const a=j,b=l-(s+1-j);labels[a]=rest.shift();labels[b]=rest.shift();mate[a]=b;mate[b]=a;}
   check(new Set(labels).size===l&&labels.every(a=>a>=0),"label allocation");
   const adjBase=(a,b)=>{const u=Math.abs(a-b);return Math.min(u,l-u)>s};
   for(let a=0;a<l;a++){check(all.slice(0,l).filter(b=>adjBase(a,b)).length===k+1,"base degree");check(mate[mate[a]]===a&&adjBase(a,mate[a]),"base matching");}
   baseCases++;
   for(let rr=0;rr<=q;rr+=poly?2:1){
    const S=new Set(two.slice(0,Math.floor(rr/2)).flat());if(rr%2)S.add(one[0]);check(S.size===rr,"subset");
    const V=[],idx=new Map();
    for(let a=0;a<l;a++)for(const x of all)if(a!==0||S.has(x)){idx.set(a*q+x,V.length);V.push([a,x]);}
    check(V.length===(l-1)*q+rr,"order");
    const adj=V.map(()=>[]),repair=V.map(()=>0);
    const surplus=(a,x)=>a===0||!adjBase(a,0)||S.has(neg(x));
    for(let i=0;i<V.length;i++){const [a,x]=V[i];for(let b=0;b<l;b++){
     if(!adjBase(a,b))continue;const y=sub(mul(labels[a],labels[b]),x),j=idx.get(b*q+y);if(j===undefined||j<=i)continue;
     if(mate[a]===b&&surplus(a,x)){check(surplus(b,y),"repair closure");repair[i]++;repair[j]++;repairEdges++;continue;}
     adj[i].push(j);adj[j].push(i);edges++;
    }}
    for(let i=0;i<V.length;i++){const [a,x]=V[i];check(adj[i].length===k,"degree");check(repair[i]===(surplus(a,x)?1:0),"repair");}
    const pairSet=new Set();
    for(const ns of adj)for(let i=0;i<ns.length;i++)for(let j=0;j<i;j++){
     const a=Math.min(ns[i],ns[j]),b=Math.max(ns[i],ns[j]),key=a*V.length+b;check(!pairSet.has(key),"four cycle");pairSet.add(key);wedges++;
    }
    graphs++;vertices+=V.length;
   }
  }
 }
 for(let c=2;c<=1000;c++){const k=2*(c*c+1),Q=k+2*c+1,lo=(k+c+1)**2,hi=(k+c+3)**2;check((k+1)*Q+c*c===lo,"first lower endpoint");check((k+2)*Q<(k+3)*Q&&lo<=(k+3)*Q&&(k+4)*Q<hi,"two blocks");bandChecks+=4;}
 return {graphs,baseCases,vertices,edges,wedges,repairEdges,bandChecks,passed:true};
}
console.log(JSON.stringify(audit(), null, 2));
