function filter(n) {
  const pairs=[], map=new Map(), key=(a,b)=>Math.min(a,b)*n+Math.max(a,b);
  for(let i=0;i<n;i++)for(let j=i;j<n;j++){map.set(key(i,j),pairs.length);pairs.push([i,j]);}
  let count=0,survive=0,classesProfile={};const examples=[];
  const patterns=[];
  function choose(i,mask,k){patterns.push([mask,k]);if(k===n-2)return;for(let j=i;j<pairs.length;j++)choose(j+1,mask|(1<<j),k+1);}
  choose(0,0,0);
  let survivesWithAbsentLoop=0;
  for(const [mask,k] of patterns){
    count++;
    const good=(a,b)=>!(mask&(1<<map.get(key(a,b))));
    const edges=pairs.filter(([a,b])=>a<b), weights=edges.map((_,i)=>i);
    const edgesAt=new Map(edges.map(([a,b],i)=>[key(a,b),i]));
    const root=i=>weights[i]===i?i:weights[i]=root(weights[i]);
    const hs=edges.map(([a,b])=>Array.from({length:n},(_,x)=>x).filter(x=>good(a,x)&&good(b,x)));
    for(let i=0;i<edges.length;i++)for(const x of hs[i])for(const y of hs[i])if(x<y)
      weights[root(i)]=root(edgesAt.get(key(x,y)));
    const forced=new Set(), ruled=new Set(), counts=new Map();
    for(let i=0;i<edges.length;i++){
      const c=root(i), h=hs[i], [a,b]=edges[i];counts.set(c,(counts.get(c)||0)+1);
      if(3*h.length>2*n+1)forced.add(c);
      if(h.length>=(n===3?2:3) && (h.length*(h.length+1)/2-k>n || (h.includes(a)&&h.includes(b))))ruled.add(c);
    }
    if([...forced].some(c=>ruled.has(c)))continue;
    let possible=[...counts].filter(([c])=>!ruled.has(c)).reduce((a,[,b])=>a+b,0);
    const goodloops=Array.from({length:n},(_,i)=>good(i,i)).filter(Boolean).length;
    if(n*n+2*possible<4*(pairs.length-k)-2*(goodloops+n))continue;
    survive++;if(goodloops<n)survivesWithAbsentLoop++;let prof=[...counts.values()].sort((a,b)=>b-a).join(',');classesProfile[prof]=(classesProfile[prof]||0)+1;
    if(examples.length<4)examples.push([pairs.filter((_,i)=>mask&(1<<i)),[...counts.values()],possible,goodloops]);
  }
  return {n,count,survive,survivesWithAbsentLoop,classesProfile};
}
function det(m) {
  if(m.length===0)return 1;
  return m[0].reduce((s,v,i)=>s+(i%2?-v:v)*det(m.slice(1).map(r=>r.filter((_,j)=>j!==i))),0);
}
function fourMidpoints() {
  const choices=[];
  for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)choices.push([a,b]);
  let patterns=0,unique=0,ordered=0,bothB3=0,near=0;
  const twoSums=a=>{const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)s.add(a[i]+a[j]);return s;};
  const b3=a=>{const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++)s.add(a[i]+a[j]+a[k]);return s.size===20;};
  for(const one of choices)for(const two of choices)for(const three of choices)for(const four of choices){
    patterns++;
    const rows=[one,two,three,four],mat=[],val=[];
    rows.forEach((pair,i)=>{
      const r=[0,0,0,0];r[i]=2;let b=0,other=i<2?2:0;
      for(const z of pair) { if(z===3)b++;else if(z!==0)r[other+z-1]--; }
      mat.push(r);val.push(b);
    });
    const de=det(mat);if(!de)continue;unique++;
    const sign=Math.sign(de), den=Math.abs(de);
    const sol=mat.map((_,k)=>sign*det(mat.map((r,i)=>r.map((u,j)=>j===k?val[i]:u))));
    const a=[0,sol[0],sol[1],den],b=[0,sol[2],sol[3],den];
    if(![a,b].every(x=>x.every((v,i)=>!i||x[i-1]<v)))continue;
    if(new Set(sol).size!==4)continue;ordered++;
    if(!b3(a)||!b3(b))continue;bothB3++;
    const s=twoSums(a),t=twoSums(b);
    if([...s].filter(x=>!t.has(x)).length<=2)near++;
  }
  return {patterns,unique,ordered,bothB3,near};
}
const smallResults=[3,4,5,6,7].map(filter);
const midpointResults=fourMidpoints();
const expected=[3,15,0,0,0];
for(let i=0;i<expected.length;i++) {
  if(smallResults[i].survive!==expected[i] || smallResults[i].survivesWithAbsentLoop!==0)
    throw Error('mask certificate');
}
if(midpointResults.near!==0 || midpointResults.patterns!==1296) throw Error('midpoint certificate');
console.log(JSON.stringify({smallResults,midpointResults}));
