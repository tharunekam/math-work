'use strict';

// node coordinated_vacancy_obstruction.js
function check(x,msg){if(!x)throw Error(msg);}
function pop(x){let b=0;while(x){x&=x-1;b++;}return b;}
function perms(xs){if(!xs.length)return [[]];return xs.flatMap(i=>perms(xs.filter(j=>j!==i)).map(p=>[i,...p]));}
const receipt={markedFamilies:0, orbitMeanIdentities:0, properMarkedIntersectionTests:0,
  squareEventDegrees:0, lockedFamilies:0, lockedBaseEdges:0, internalPaths:0,
  detectedFourCycles:0, minimumQ3Faces:{}, seedGraphChecks:0};
for(let n=2;n<=3;n++){
  const faces=[];
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let x=0;x<1<<n;x++)
    if(!(x&((1<<i)|(1<<j))))faces.push([x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)].sort((a,b)=>a-b));
  const lookup=new Map(faces.map((f,k)=>[f.join(','),k])), isos=[];
  for(const pi of perms(Array.from({length:n},(_,i)=>i)))for(let shift=0;shift<1<<n;shift++)
    isos.push(faces.map(f=>lookup.get(f.map(x=>pi.reduce((z,j,i)=>z^(((x>>i)&1)<<j),shift)).sort((a,b)=>a-b).join(','))));
  const m=faces.length,N=1<<m;const sets=Array.from({length:N},(_,s)=>isos.map(f=>f.reduce((out,b,i)=>out|(((s>>i)&1)<<b),0)));
  for(let s=0;s<N;s++){
    receipt.markedFamilies++;
    let min2=m,min3=m,S2=0,S3=0;
    for(const a of sets[s]){const v=s&a;min2=Math.min(min2,pop(v));S2+=pop(v);
      for(const b of sets[s]){min3=Math.min(min3,pop(v&b));S3+=pop(v&b);}}
    check(S2*m===isos.length*pop(s)**2,'orbit mean two');
    check(S3*m*m===isos.length**2*pop(s)**3,'orbit mean three');
    receipt.orbitMeanIdentities+=2;
    if(n===3)for(const [q,v] of [[2,min2],[3,min3]])if(v)receipt.minimumQ3Faces[q]=Math.min(receipt.minimumQ3Faces[q]??m,pop(s));
    if(pop(s)**2<m)check(min2===0,'first moment elimination');
    if(pop(s)**3<m*m)check(min3===0,'third moment elimination');
  }
  for(const a of isos)for(const b of isos){
    const masks=faces.map((_,i)=>(1<<i)|(1<<a[i])|(1<<b[i]));
    for(let i=0;i<m;i++){const neighbors=masks.reduce((z,f)=>z+Number(Boolean(f&masks[i])),0);
      check(neighbors<=9,'q-squared overlap');receipt.squareEventDegrees++;}
    for(let s=0;s<N;s++)for(let i=0;i<m;i++){
      check((masks[i]&s)===masks[i] ? [i,a[i],b[i]].every(j=>s&(1<<j)) : [i,a[i],b[i]].some(j=>!(s&(1<<j))),'matching preimage event');
      receipt.properMarkedIntersectionTests++;
    }
  }
}
function lock(n,faces){
  const base=new Set(),edges=new Map(),key=(x,y)=>x<y?x+'/'+y:y+'/'+x;
  for(const [x,i,j] of faces){const a=1n<<BigInt(i),b=1n<<BigInt(j),v=[x,x^a,x^b,x^a^b];v.forEach(y=>base.add(y));
    for(const [s,t,k]of [[0,1,i],[2,3,i],[0,2,j],[1,3,j]])edges.set(key(v[s],v[t]),[v[s],v[t],k]);}
  const used=new Set(base), roles=new Map(),H=new Map();
  const join=(x,y)=>{if(!H.has(x))H.set(x,new Set());if(!H.has(y))H.set(y,new Set());H.get(x).add(y);H.get(y).add(x);};
  for(const [x,y,a] of edges.values()){let found=false;
    for(let k=0;k<n;k++){if(k===a)continue;const bit=1n<<BigInt(k),u=x^bit,v=y^bit;if(used.has(u)||used.has(v))continue;
      used.add(u);used.add(v);roles.set(u,[a,k]);roles.set(v,[a,k]);found=true;break;}
    check(found,'fresh lock labels');}
  // Reconstruct the actual graph from the prescribed labels alone.
  for(const [u,[a,b]] of roles){const v=u^(1n<<BigInt(a)),r=roles.get(v);if(!r||r[0]!==a||r[1]!==b||u>v)continue;
    const x=u^(1n<<BigInt(b)),y=v^(1n<<BigInt(b));
    if(base.has(x)&&base.has(y)){join(x,u);join(u,v);join(v,y);receipt.internalPaths++;}}
  for(const nbr of H.values())for(const e of nbr)check(H.has(e),'undirected');
  const pairs=new Set();
  for(const nbr of H.values())for(const u of nbr)for(const v of nbr)if(u<v){
    const k=key(u,v);check(!pairs.has(k),'four-cycle in lock graph');pairs.add(k);}
  for(const [x,y] of edges.values()){check(!H.get(x)?.has(y),'base edge absent');let ok=false;
    for(const u of H.get(x))for(const v of H.get(u))if(H.get(v).has(y))ok=true;
    check(ok,'permanent three-edge witness');receipt.lockedBaseEdges++;}
  check(used.size<=12*faces.length,'support size');receipt.lockedFamilies++;
}
for(let q=1;q<=6;q++)for(let seed=0;seed<40;seed++){
  const n=24*q+2,fs=[];
  for(let h=0;h<q;h++){
    const i=(seed%4===0?0:(seed+3*h)%7),j=(i+1+(seed%4===1?0:h%4))%9;
    let x=seed%4===0?0n:seed%4===1?1n<<BigInt((10+h)%n):
       seed%4===2?BigInt((seed*17+h*5)%32):(1n<<BigInt(30+h))^BigInt(seed*31);
    x&=~((1n<<BigInt(i))|(1n<<BigInt(j)));fs.push([x,i,j]);
  }
  lock(n,fs);
}
// Test the unconstrained random role construction on complete Q4 host square charts.
let rnd=149;function rng(){rnd=(Math.imul(1664525,rnd)+1013904223)>>>0;return rnd;}
for(let test=0;test<384;test++){
  const n=4,N=1<<n,R=Array.from({length:N},()=>{const t=rng()%3,a=rng()%n,b=(a+1+rng()%(n-1))%n;return[t,a,b];});
  const H=Array.from({length:N},()=>new Set()),join=(x,y)=>{H[x].add(y);H[y].add(x);};
  for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))&&R[x][0]===0&&R[x^(1<<i)][0]===0&&pop(x&((1<<i)-1))%2===0)join(x,x^(1<<i));
  for(let u=0;u<N;u++){const[t,a,b]=R[u],v=u^(1<<a),x=u^(1<<b),y=v^(1<<b);
    if(t===2&&u<v&&R[v][0]===2&&R[v][1]===a&&R[v][2]===b&&R[x][0]===1&&R[y][0]===1){join(x,u);join(u,v);join(v,y);}}
  for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!(x&((1<<i)|(1<<j)))){
    const y=x^(1<<i),z=x^(1<<j),w=y^(1<<j);check(!(H[x].has(y)&&H[x].has(z)&&H[w].has(y)&&H[w].has(z)),'full actual square');}
  receipt.seedGraphChecks++;
}
function adjacentGadget(n,k,l) {
  const [i,j]=Array.from({length:n},(_,a)=>a).filter(a=>a!==k&&a!==l);
  const x=1<<i,y=1<<j,K=1<<k,L=1<<l, bases=[0,...Array.from({length:n},(_,r)=>r).filter(r=>![i,j,k,l].includes(r)).map(r=>1<<r)];
  const edges=[],vertices=[];
  for(const z of bases) {
    for(const a of [0,x,y,x^y]){for(const shift of [0,K,L])vertices.push(z^a^shift);
      edges.push([z^a,k],[z^a,l]);}
    edges.push([z^K,i],[z^K^y,i],[z^L,j],[z^L^x,j]);
  }
  return {i,j,k,l,bases,vertices,edges};
}
function adjacentChecks(n,all) {
  const used=new Set(),edges=new Set(),gadgets=[];let seed=8491,tries=0;
  function eid(x,i){return (x&~(1<<i))*n+i;}
  for(let k=0;k<n;k++)for(let l=0;l<k;l++){
    if(!all&&gadgets.length)continue;
    const g=adjacentGadget(n,k,l);let shift;
    do {seed=(Math.imul(1664525,seed)+1013904223)>>>0;
      shift=all?seed&((1<<n)-1):0;tries++;}
    while(g.vertices.some(x=>used.has(x^shift)));
    check(g.vertices.length===12*(n-3)&&new Set(g.vertices).size===g.vertices.length,'gadget support');
    for(const x of g.vertices)used.add(x^shift);
    for(const [x,i]of g.edges)edges.add(eid(x^shift,i));
    gadgets.push({...g,shift});
  }
  const has=(x,i)=>edges.has(eid(x,i));
  function fullIfAdded(x,i){
    for(let j=0;j<n;j++)if(i!==j&&has(x,j)&&has(x^(1<<i),j)&&has(x^(1<<j),i))return true;
    return false;
  }
  let completions=0;
  if(!all){for(let x=0;x<1<<n;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))&&!has(x,i)&&!fullIfAdded(x,i)){edges.add(eid(x,i));completions++;}
    for(let x=0;x<1<<n;x++)for(let i=0;i<n;i++)if(!(x&(1<<i)))check(has(x,i)!==fullIfAdded(x,i),'actual saturated completion');
  }else{
    for(const key of edges){const i=key%n,x=(key-i)/n;check(!fullIfAdded(x,i),'actual large implanted graph is square-free');}
  }
  let locked=0;
  for(const {i,j,k,l,shift}of gadgets){
    const found=[];
    for(let r=0;r<n;r++){
      const root=shift^(1<<r),side=[[root,i],[root,j],[root^(1<<i),j],[root^(1<<j),i]];
      if(side.some(([x,d])=>has(x,d)))found.push(r);
      else for(const [x,d]of side){check(fullIfAdded(x,d),'permanently empty nearby face');locked++;}
    }
    check(found.length===2&&found.includes(k)&&found.includes(l),'exact two covering translations');
  }
  return {n,gadgets:gadgets.length,sites:used.size,initialOrCompletedEdges:edges.size,
    consideredTranslations:tries,permanentSideWitnesses:locked,greedyAdditions:completions};
}
receipt.onePairSaturated=[4,5,6,7,8].map(n=>adjacentChecks(n,false));
receipt.simultaneous25=adjacentChecks(25,true);
console.log(JSON.stringify(receipt,null,2));
