// F25 = F5[j]/(j^2+2). Vertex 25 is the second endpoint at digit zero.
const mod = x => (x % 5 + 5) % 5;
const V = Array.from({length:25}, (_,i)=>i);
const pack = (x,y) => mod(x)+5*mod(y);
const sub = (a,b) => pack(a%5-b%5, Math.floor(a/5)-Math.floor(b/5));
const dot = (a,b) => mod((a%5)*(b%5)+2*Math.floor(a/5)*Math.floor(b/5));
const b = i => 2**i;
const norms = V.map(x=>V.map(y=>dot(sub(x,y),sub(x,y))));
function allow(S,axial,tags,h){
 const U=[...S,25],get=x=>x===25?0:x,hue=(x,y)=>norms[get(x)][get(y)];
 const id=(x,y)=>Math.min(x,y)*26+Math.max(x,y);
 const edges=[];for(const x of U)for(const y of U)if(x<y&&hue(x,y)===h)edges.push([x,y]);
 const parents=new Map(edges.map(([x,y])=>[id(x,y),id(x,y)]));
 function root(x){while(parents.get(x)!==x){parents.set(x,parents.get(parents.get(x)));x=parents.get(x);}return x;}
 function join(x,y){parents.set(root(x),root(y));}
 const tag=x=>(tags>>axial.indexOf(x))&1;
 function flip(x,s,t){
  if(get(x)===0)return s?(x===25?0:25):x;
  const y=pack((s?-1:1)*(x%5),(t?-1:1)*(x/5|0));
  if(!S.includes(y))return -1;
  if(x%5===0&&y!==x&&tag(x)!==tag(y))return -1;
  return y;
 }
 for(const [x,y] of edges)for(const [s,t] of [[1,0],[0,1],[1,1]]){
  const a=flip(x,s,t),c=flip(y,s,t);if(a>=0&&c>=0)join(id(x,y),id(a,c));
 }
 const groups=[...new Set(edges.map(([x,y])=>root(id(x,y))))],ix=(x,y)=>groups.indexOf(root(id(x,y)));
 const weight=groups.map(g=>edges.filter(([x,y])=>root(id(x,y))===g).length);
 const p0=S.find(x=>norms[0][x]===h&&x%5!==0)%5;
 const signs=Array(groups.length).fill(-1);
 for(const x of S)if(x&&norms[0][x]===h){
  let label=x%5===0?tag(x):+(x%5===p0);
  for(const z of [0,25]){
   const g=ix(x,z),v=label^+(z===25&&x%5!==0);
   if(signs[g]>=0&&signs[g]!==v)return false;
   signs[g]=v;
  }
 }
 const cls=[];
 for(let i=0;i<U.length;i++)for(let j=0;j<i;j++){
  const x=U[i],y=U[j],commons=U.filter(z=>hue(x,z)===h&&hue(y,z)===h);
  if(hue(x,y)===h)for(const z of commons)cls.push([ix(x,y),ix(x,z),ix(y,z)]);
 }
 // Each triangle uses two colours. Propagate every forced orbit, then check the mass by subset sum.
 let changed=true;
 while(changed){
  changed=false;
  for(const C of cls){
   const unique=[...new Set(C)];
   for(let k=0;k<=1;k++){
    if(unique.some(i=>signs[i]===1-k))continue;
    const free=unique.filter(i=>signs[i]<0);
    if(!free.length)return false;
    if(free.length===1){signs[free[0]]=1-k;changed=true;}
   }
  }
 }
 let sums=new Set([0]);
 for(let i=0;i<groups.length;i++){
  const next=new Set();
  for(const s of sums){if(signs[i]!==0)next.add(s);if(signs[i]!==1&&s+weight[i]<=19)next.add(s+weight[i]);}
  sums=next;
 }
 return sums.has(19);
}
const rows={tested:0,mass:0,projection:0,profiles:{},survivingSupports:0,axisAssignments:0,survivingAxisAssignments:0,witnesses:[]};
function visit(T,start){
 if(T.length!==8){for(let x=start;x<=25-(8-T.length);x++){T.push(x);visit(T,x+1);T.pop();}return;}
 rows.tested++;const size=[0,0,0,0,0],m=T.reduce((a,x)=>a|b(x),0);
 for(let i=0;i<8;i++){size[norms[0][T[i]]]--;for(let j=0;j<i;j++)size[norms[T[i]][T[j]]]++;}
 if(size.slice(1).some(k=>k!==5))return;
 rows.mass++;
 const S=V.filter(x=>!(m&b(x))),profile=[];
 for(let h=1;h<=4;h++){
  const Y=S.filter(y=>norms[0][y]===h);
  const signed=new Set(Y.map(y=>Math.min(y%5,mod(-y%5))).filter(Boolean));
  if(signed.size>1)return;
  profile.push(Y.length);
 }
 if(S.some(y=>y!==0 && y%5!==0 && Math.floor(y/5)===0))throw Error("unexpected horizontal off-axis digit");
 rows.projection++;let sig=profile.join(',');rows.profiles[sig]=(rows.profiles[sig]??0)+1;
 let hits=0;const p=Array.from({length:5},(_,h)=>S.find(y=>y%5!==0&&norms[0][y]===h)%5);
 const core=S.filter(y=>{if(y===0)return true;return y%5!==0&&S.includes(sub(0,y));});
 const axial=S.filter(x=>x!==0&&x%5===0);
 for(let tags=0;tags<2**axial.length;tags++){rows.axisAssignments++;
 let ok=true;
 for(let i=0;i<axial.length;i++){
   const x=axial[i],j=axial.indexOf(sub(0,x));if(j<0||j<=i||((tags>>i)&1)===((tags>>j)&1))continue;
   const ty=x/5|0,h=norms[0][x];
   for(const z of core){
     const hz=norms[x][z],g=mod(p[h]*(ty-(z/5|0))),v=mod(ty*p[hz]);
     if(g!==0&&g!==v&&g!==mod(-v)){ok=false;break;}
   }
 }
 if(!ok)continue;
 if(![1,2,3,4].every(h=>allow(S,axial,tags,h)))continue;hits++;rows.survivingAxisAssignments++;if(rows.witnesses.length<5)rows.witnesses.push({T:[...T],S,axial,tags,profile});}if(hits)rows.survivingSupports++;
}
visit([],1);
console.log(JSON.stringify(rows,null,2));
