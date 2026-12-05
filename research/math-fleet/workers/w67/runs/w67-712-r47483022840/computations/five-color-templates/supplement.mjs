const N=5;
const allCoords=[];
for(let i=0;i<N;i++)for(let j=i;j<N;j++)for(let k=j;k<N;k++)allCoords.push([i,j,k]);
const words=allCoords.filter(([i,j,k])=>i!==k);
const index=(i,j,k)=>25*i+5*j+k;
const planes=[];
for(let a=1;a<243;a++){
  let z=a;const h=[];
  for(let j=0;j<5;j++){h.push((z%3)-1);z=Math.floor(z/3)}
  if(h.find(x=>x!==0)!==1 || !h.includes(-1))continue;
  planes.push(h);
}
function tensorFor(mask){
  const t=new Float64Array(125);
  for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){
    const v=[i,j,k].sort((a,b)=>a-b);
    const w=words.findIndex(c=>c[0]===v[0]&&c[1]===v[1]&&c[2]===v[2]);
    t[index(i,j,k)]=w>=0 && ((mask>>>w)&1) ? -4:5;
  }return t;
}
const rayStart=()=>Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>j<=i?1/(i+1):0));
function tr(t,u,v,w){
  let s=0;
  for(let i=0;i<5;i++)if(u[i])for(let j=0;j<5;j++)if(v[j]){
    let z=0;for(let k=0;k<5;k++)z+=t[index(i,j,k)]*w[k];
    s+=u[i]*v[j]*z;
  }return s;
}
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const distance=(a,b)=>a.reduce((s,x,i)=>s+(x-b[i])**2,0);
function search(mask,mode,depthLimit=32,nodeLimit=3500){
  const t=tensorFor(mask), cache=new Map();let nodes=0;
  const values=(u,v,w)=>{const k=[u.id,v.id,w.id].sort((a,b)=>a-b).join(',');
    if(!cache.has(k))cache.set(k,tr(t,u,v,w));return cache.get(k)};
  let next=0;
  function visit(rays,dep){
    if(++nodes>nodeLimit)return false;
    let bad=null;
    for(const [i,j,k] of allCoords){const v=values(rays[i],rays[j],rays[k]);
      if(v < -1.e-12 && (bad===null || v<bad[0]))bad=[v,i,j,k]}
    if(bad===null)return 0;
    if(dep>=depthLimit || bad[1]===bad[3])return false;
    let p=bad[1],q=bad[3],far=-1;
    const choices=mode%4===1||mode%4===3?[0,1,2,3,4]:bad.slice(1);
    for(const i of choices)for(const j of choices)if(i<j){
      const d=distance(rays[i],rays[j]);
      if(d>far){far=d;p=i;q=j}
    }
    const u=rays[p],v=rays[q];
    let weight=0.5,kind=-1;
    if(mode>=2){
      const a=values(u,u,u),b=values(u,u,v),c=values(u,v,v),d=values(v,v,v);
      const objective=x=>a*(1-x)**3+3*b*(1-x)**2*x+3*c*(1-x)*x*x+d*x**3;
      let best=objective(weight);
      for(let j=0;j<planes.length;j++){
        const s=dot(u,planes[j]),e=dot(v,planes[j]);
        if(s*e >= -1e-17)continue;
        const x=s/(s-e);
        if(x<0.07 || x>0.93)continue;
        const score=objective(x);
        if(score<best-1.e-12){best=score;weight=x;kind=j}
      }
      if(best>1.e-9 && mode<4){weight=.5;kind=-1}
    }
    const w=u.map((x,i)=>(1-weight)*x+weight*v[i]);w.id=next++;
    const first=[...rays],second=[...rays];first[p]=w;second[q]=w;
    const left=visit(first,dep+1);
    if(left===false)return false;
    const right=visit(second,dep+1);
    if(right===false)return false;
    return [p,q,kind,left,right];
  }
  const roots=rayStart();roots.forEach(v=>v.id=next++);
  return visit(roots,0);
}
function tangentSearch(mask,mode,depthLimit=32,nodeLimit=3500){
  const t=tensorFor(mask), cache=new Map();let nodes=0;
  const values=(u,v,w)=>{const k=[u.id,v.id,w.id].sort((a,b)=>a-b).join(',');
    if(!cache.has(k))cache.set(k,tr(t,u,v,w));return cache.get(k)};
  let next=0;
  function visit(rays,dep){
    if(++nodes>nodeLimit)return false;
    let bad=null;
    for(const [i,j,k] of allCoords){const v=values(rays[i],rays[j],rays[k]);
      if(v < -1.e-12 && (bad===null || v<bad[0]))bad=[v,i,j,k]}
    if(bad===null)return 0;
    if(dep>=depthLimit || bad[1]===bad[3])return false;
    let p=bad[1],q=bad[3],far=-1;
    let choices=bad.slice(1); const distinct=[...new Set(choices)]; if(distinct.length===3){choices=distinct.filter(i=>values(rays[i],rays[i],rays[i])>1e-11); if(choices.length<2)choices=distinct; if(mode>=8 && choices.length===3){const sorted=choices.map(i=>[values(rays[i],rays[i],rays[i]),i]).sort((a,b)=>a[0]-b[0]);if(sorted[0][0]<sorted[1][0]*0.8)choices=sorted.slice(1).map(x=>x[1]);}}
    for(const i of choices)for(const j of choices)if(i<j){
      const d=distance(rays[i],rays[j]);
      if(d>far){far=d;p=i;q=j}
    }
    const u=rays[p],v=rays[q];
    let weight=0.5,kind=-1;
    if(mode>=2){
      const a=values(u,u,u),b=values(u,u,v),c=values(u,v,v),d=values(v,v,v);
      const objective=x=>a*(1-x)**3+3*b*(1-x)**2*x+3*c*(1-x)*x*x+d*x**3;
      let best=objective(weight);
      for(let j=0;j<planes.length;j++){
        const s=dot(u,planes[j]),e=dot(v,planes[j]);
        if(s*e >= -1e-17)continue;
        const x=s/(s-e);
        if(x<0.07 || x>0.93)continue;
        const score=objective(x);
        if(score<best-1.e-12){best=score;weight=x;kind=j}
      }
      if(best>1.e-9 && mode<4){weight=.5;kind=-1}
    }
    const w=u.map((x,i)=>(1-weight)*x+weight*v[i]);w.id=next++;
    const first=[...rays],second=[...rays];first[p]=w;second[q]=w;
    const left=visit(first,dep+1);
    if(left===false)return false;
    const right=visit(second,dep+1);
    if(right===false)return false;
    return [p,q,kind,left,right];
  }
  const roots=rayStart();roots.forEach(v=>v.id=next++);
  return visit(roots,0);
}
function replay(mask,tree){
  const t=Array.from(tensorFor(mask),BigInt);
  const roots=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>j<=i?1n:0n));
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let nodes=0;
  function visit(rays,branch){
    nodes++;
    if(branch===0){
      for(const [a,b,c] of allCoords){
        let s=0n;
        for(let i=0;i<5;i++)if(rays[a][i])for(let j=0;j<5;j++)if(rays[b][j]){
          let z=0n;
          for(let k=0;k<5;k++)z+=t[index(i,j,k)]*rays[c][k];
          s+=rays[a][i]*rays[b][j]*z;
        }
        if(s<0n)return false;
      }
      return true;
    }
    if(!Array.isArray(branch)||branch.length!==5)return false;
    const [p,q,kind,left,right]=branch;
    if(!Number.isInteger(p)||!Number.isInteger(q)||p<0||q>=5||p>=q||!Number.isInteger(kind)||kind< -1||kind>=planes.length)return false;
    const u=rays[p],v=rays[q];
    let A=v.reduce((a,b)=>a+b),B=u.reduce((a,b)=>a+b);
    if(kind!==-1){
      const h=planes[kind].map(BigInt);
      A=v.reduce((s,x,i)=>s+x*h[i],0n);B=-u.reduce((s,x,i)=>s+x*h[i],0n);
      if(A*B<=0n)return false;
      if(A<0n){A=-A;B=-B}
    }
    let w=u.map((x,i)=>A*x+B*v[i]);
    const g=w.reduce(gcd,0n);w=w.map(x=>x/g);
    const first=[...rays],second=[...rays];first[p]=w;second[q]=w;
    return visit(first,left)&&visit(second,right);
  }
  return {ok:visit(roots,tree),nodes};
}

import fs from 'node:fs';
const frontier=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const output=[];
function convert(t){return t===0?0:[t[0],t[1],t[2]===-1?null:planes[t[2]],convert(t[3]),convert(t[4])]}
for(const [code,mask] of frontier.unresolved){
  let tree=false;
  for(const [alg,modes,depth,limit] of [[search,[2,3,0,1,4,5,6,7],35,2000],[tangentSearch,[2,4,8,0],40,2600]]){
    for(const mode of modes){
      const found=alg(mask,mode,depth,limit);
      if(found!==false && replay(mask,found).ok){tree=found;break}
    }
    if(tree!==false)break;
  }
  if(tree===false)throw Error('Uncertified mask '+mask);
  output.push([code,mask,convert(tree)]);
}
output.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
fs.writeFileSync(process.argv[3],JSON.stringify({schema:"five-color-supplement-v1",initial_frontier:"10168a3196c8ae832ada7d602e5a882d97a99af3",rows:output}));
