import {readFileSync} from 'node:fs';
const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url),'utf8'));
function lineCircle(P){const n=P.length,Q=([a,b])=>a*a+a*b+b*b;let line=0,circle=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const [x,y]=P[i],[u,v]=P[j];line=Math.max(line,P.filter(([a,b])=>(a-x)*(v-y)===(b-y)*(u-x)).length);for(let k=0;k<j;k++){const [w,z]=P[k],A=u-x,B=v-y,C=Q(P[j])-Q(P[i]),d=w-x,e=z-y,f=Q(P[k])-Q(P[i]),D=A*e-B*d;if(!D)continue;const U=C*e-B*f,V=A*f-C*d;circle=Math.max(circle,P.filter(([a,b])=>D*(Q([a,b])-Q(P[i]))===U*(a-x)+V*(b-y)).length)}}return [line,circle]}
function newMate(P,t){
 const q=(x,y)=>x*x+x*y+y*y,n=P.length,labels=new Set();for(let i=0;i<n;i++)for(let j=0;j<i;j++)labels.add(q(P[i][0]-P[j][0],P[i][1]-P[j][1]));const L=[...labels],extra=8-L.length,V=P[t],pts=P.filter((_,i)=>i!==t),solutions=new Map();let triples=0,assign=0,sameDigit=0;
 if(extra){const [line,circle]=lineCircle(pts);if(line+circle>=pts.length)throw Error('insufficient ordinary anchors')}
 let done=false;
 for(let i=0;i<pts.length&&!done;i++)for(let j=0;j<i&&!done;j++)for(let k=0;k<j&&!done;k++){
 const [x,y]=pts[i],[u,v]=pts[j],[f,g]=pts[k],A=2*(u-x)+v-y,B=u-x+2*(v-y),C=2*(f-x)+g-y,D=f-x+2*(g-y),den=A*D-B*C;if(!den)continue;triples++;
 for(const a of L)for(const b of L)for(const c of L){assign++;const rhs1=a-b-q(x,y)+q(u,v),rhs2=a-c-q(x,y)+q(f,g);let X=rhs1*D-B*rhs2,Y=A*rhs2-rhs1*C,d=den;if(q(X-d*x,Y-d*y)!==a*d*d)continue;
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a};const z=gcd(d,gcd(X,Y));X/=z;Y/=z;d/=z;if(d<0){d=-d;X=-X;Y=-Y}if(d%5===0||(X-d*V[0])%5||(Y-d*V[1])%5)continue;if(P.some(([x,y])=>X===x*d&&Y===y*d))continue;sameDigit++;
 const added=new Set(),old=q(X-d*V[0],Y-d*V[1]);for(const [r,s] of pts){const val=q(X-d*r,Y-d*s);if(!L.some(h=>h*d*d===val))added.add(val)}if(added.size>extra)continue;
 solutions.set([X,Y,d].join(),{X,Y,d,old,extras:[...added]});
 }
 if(!extra)done=true;
 }
 return {triples,assign,sameDigit,solutions:[...solutions.values()]};
}
function representatives(size) {
  const residue = x => (x % 5 + 5) % 5;
  const points = Array.from({length: 25}, (_, i) => [i % 5, Math.floor(i / 5)]);
  const maps = [];
  for (const [a, b] of points) {
    for (let rotation = 0; rotation < 6; rotation++) {
      for (const reflect of [false, true]) {
        maps.push(points.map(([x, y]) => {
          if (reflect) [x, y] = [y, x];
          for (let j = 0; j < rotation; j++) [x, y] = [-y, x + y];
          return residue(x + a) + 5 * residue(y + b);
        }));
      }
    }
  }
  const visited = new Uint8Array(1 << 25);
  const records = [];
  let total = 0;
  function visit(first, needed, mask, holes) {
    if (needed === 0) {
      total++;
      if (visited[mask]) return;
      for (const perm of maps) {
        let translated = 0;
        for (const j of holes) translated |= 1 << perm[j];
        visited[translated] = 1;
      }
      records.push([...holes]);
      return;
    }
    for (let j = first; j <= 25 - needed; j++) {
      holes.push(j);
      visit(j + 1, needed - 1, mask | (1 << j), holes);
      holes.pop();
    }
  }
  visit(0, 25 - size, 0, []);
  return {records, total};
}

function duplicateMaximum(size,limit){
 const {records}=representatives(size),adj=Array.from({length:25},(_,a)=>Array.from({length:25},(_,b)=>{const x=a%5-b%5,y=(a/5|0)-(b/5|0);return (x*x+x*y+y*y)%5===1?1:0})),max=Array(limit+1).fill(0),positive=Array(limit+1).fill(null);
 for(const holes of records){const H=new Set(holes),S=Array.from({length:25},(_,i)=>i).filter(i=>!H.has(i)),deg=Array.from({length:25},(_,v)=>S.reduce((s,k)=>s+adj[v][k],0)),base=S.reduce((s,k)=>s+deg[k],0)/2;
 function go(start,chosen,added){const t=chosen.length,c=base+added;if(c>max[t]){max[t]=c;positive[t]={holes:[...holes],extra:[...chosen]}}if(t===limit)return;
 for(let i=start;i<S.length;i++){const v=S[i];if(t>=2&&chosen[t-1]===v&&chosen[t-2]===v)continue;let e=deg[v];for(const w of chosen)e+=adj[v][w];chosen.push(v);go(i,chosen,added+e);chosen.pop()}}
 go(0,[],0);
 }
 return {size,limit,max,positive};
}
const catalog = {16:read('./complete-sixteen.json').models}; for(const r of read('./triangular-shapes.json'))catalog[r.n]=Object.keys(r.shapes);
const mates=[];for(const n of [16,17,18,19]){const shapes=catalog[n],r={n,shapes:shapes.length,matings:0,triples:0,assign:0,sameDigit:0,survivors:[]};for(const s of shapes){const P=s.split(';').map(p=>p.split(',').map(Number));for(let t=0;t<n;t++){r.matings++;const x=newMate(P,t);r.triples+=x.triples;r.assign+=x.assign;r.sameDigit+=x.sameDigit;if(x.solutions.length)r.survivors.push({s,t,solutions:x.solutions})}}if(r.survivors.length)throw Error('a mate was possible');mates.push(r)}
const weighted=Array.from({length:10},(_,i)=>duplicateMaximum(16+i,3));console.log(JSON.stringify({mates,weighted},null,2));
