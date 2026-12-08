// Ring and tangent lift tests for 17 distinct digits and eight actual distances.
const mod = (x, m) => (x % m + m) % m;
const points = Array.from({length: 625}, (_, i) => i);
function digits(point) {
  const x = point % 25, y = Math.floor(point / 25);
  return [x % 5, y % 5, Math.floor(x / 5), Math.floor(y / 5)];
}
const decoded = points.map(digits);
function build(mode) {
  function label(a, b) {
    const [x,y,u,v] = decoded[a], [X,Y,U,V] = decoded[b];
    const dx = x-X, dy = y-Y, norm = dx*dx + 2*dy*dy;
    if (mode === 'tangent') return mod(norm,5) + 5*mod(2*dx*(u-U)+4*dy*(v-V),5);
    return mod((dx+5*(u-U))**2+2*(dy+5*(v-V))**2,25);
  }
  return points.map(i => Uint8Array.from(points, j => label(i,j)));
}
function search(table, mode, palette, condition, stats, size, uniqueCodes=null, support=null, onClique=null) {
  const allowed = new Set(palette);
  const split = new Set([1,2,3,4].filter(h => palette.filter(x => x%5===h).length===2));
  const v = points.filter(x => (!support || support.has(decoded[x][0]+5*decoded[x][1])) &&
    allowed.has(table[0][x]) && allowed.has(table[1][x]));
  const bits = v.map((_,i) => 1n << BigInt(i));
  const neighbors = v.map(() => 0n);
  for (let i=0;i<v.length;i++) for (let j=0;j<i;j++) if (allowed.has(table[v[i]][v[j]])) {
    neighbors[i] |= bits[j]; neighbors[j] |= bits[i];
  }
  const index = new Map(bits.map((b,i) => [b,i]));
  const chosen = [0,1];
  function triangleAt(x) {
    for (let i=0;i<chosen.length;i++) for (let j=0;j<i;j++) {
      const a=chosen[i], b=chosen[j], h=table[a][x];
      if ((uniqueCodes ? uniqueCodes.has(h) : split.has(h%5)) && table[b][x]===h && table[a][b]===h) return true;
    }
    return false;
  }
  function complete(mask, need) {
    stats.nodes++;
    if (!need) {
      if(onClique){onClique([...chosen]);return null;}
      return [...chosen];
    }
    const order=[], bounds=[];
    let rest=mask, colors=0;
    while (rest) {
      colors++;
      let independent=rest;
      while (independent) {
        const bit=independent & -independent, i=index.get(bit);
        order.push(i); bounds.push(colors); rest ^= bit;
        independent=(independent ^ bit) & ~neighbors[i];
      }
    }
    for (let j=order.length-1;j>=0;j--) {
      if (bounds[j]<need) return null;
      const i=order[j], x=v[i];
      mask ^= bits[i];
      if (condition==='noTriangle' && triangleAt(x)) continue;
      chosen.push(x);
      const found=complete(mask & neighbors[i],need-1);
      if (found) return found;
      chosen.pop();
    }
    return null;
  }
  let mask=(1n<<BigInt(v.length))-1n;
  if (mode==='ring') return complete(mask,size-2);
  for (let i=0;i<v.length;i++) {
    const [,y,u,w]=decoded[v[i]];
    if (!u&&!w) continue;
    mask ^= bits[i];
    chosen.push(v[i]);
    let remaining=mask & neighbors[i];
    if (condition!=='nonaffine' || y===0) {
      const found=complete(remaining,size-3);
      if (found) return found;
    } else {
      // This moved point fixes the only candidate for the two slopes.
      for (let j=0;j<v.length;j++) if (remaining & bits[j]) {
        const [,Y,U,W]=decoded[v[j]];
        if (!mod(y*U-Y*u,5) && !mod(y*W-Y*w,5)) continue;
        remaining ^= bits[j]; chosen.push(v[j]);
        const found=complete(remaining & neighbors[j],size-4);
        if (found) return found;
        chosen.pop();
      }
    }
    chosen.pop();
  }
  return null;
}
function sixteen(mode){const tab=build(mode),options=[1,2,3,4].map(h=>{const a=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)if(h!==1||!i)a.push([h+i*5,h+j*5]);return a}),r=[],stats={nodes:0};for(const a of options[0])for(const b of options[1])for(const c of options[2])for(const d of options[3]){const p=[...a,...b,...c,...d];if(search(tab,mode,p,'any',stats,16))r.push(p)}return {mode,p:r,stats}}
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
function unitPortfolios(holes,maxDimension=4){const md=(x,m=5)=>(x%m+m)%m,H=new Set(holes),S=Array.from({length:25},(_,i)=>i).filter(i=>!H.has(i)),n=S.length,Q=S.map(i=>[i%5,i/5|0]),sq=(x,y)=>x*x+x*y+y*y;
let a,b;outer:for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(md(sq(Q[i][0]-Q[j][0],Q[i][1]-Q[j][1]))===1){a=j;b=i;break outer}
const [u,v]=[Q[b][0]-Q[a][0],Q[b][1]-Q[a][1]],P=Q.map(([x,y])=>{x-=Q[a][0];y-=Q[a][1];return [md(x*(u+v)+y*v),md(-x*v+y*u)]});if(P[b].join()!=='1,0')throw Error('anchors');
const es=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++){let x=P[i][0]-P[j][0],y=P[i][1]-P[j][1];if(md(sq(x,y))===1)es.push([i,j,x,y])}
const rows=[];for(const [i,j,x,y] of es){const r=Array(2*n+1).fill(0);r[2*i]=2*x+y;r[2*i+1]=x+2*y;r[2*j]=-r[2*i];r[2*j+1]=-r[2*i+1];r[2*n]=(sq(x,y)-1)/5;rows.push(r.map(x=>md(x)))}
for(const i of [a,b])for(let j=0;j<2;j++){const r=Array(2*n+1).fill(0);r[2*i+j]=1;rows.push(r)}
const piv=[];let rank=0;for(let i=0;i<2*n;i++){let p=rank;while(p<rows.length&&!rows[p][i])p++;if(p===rows.length)continue;[rows[p],rows[rank]]=[rows[rank],rows[p]];const A=rows[rank],inv=[0,1,3,2,4][A[i]];for(let j=i;j<=2*n;j++)A[j]=md(A[j]*inv);for(let z=0;z<rows.length;z++)if(z!==rank&&rows[z][i]){const k=rows[z][i];for(let j=i;j<=2*n;j++)rows[z][j]=md(rows[z][j]-k*A[j])}piv.push(i);rank++}
const vars=Array.from({length:2*n},(_,i)=>i).filter(i=>!piv.includes(i)),ring=!rows.some(r=>!r.slice(0,-1).some(Boolean)&&r[2*n]);const cases=[];if(vars.length<=maxDimension)for(const mode of ['ring','tangent']){if(mode==='ring'&&!ring)continue;for(let k=mode==='ring'?0:1;k<5**vars.length;k++){const s=Array(2*n).fill(0);for(let l=0;l<vars.length;l++)s[vars[l]]=Math.floor(k/5**l)%5;for(let t=0;t<rank;t++)s[piv[t]]=md(-(mode==='ring'?rows[t][2*n]:0)-vars.reduce((p,j)=>p+s[j]*rows[t][j],0));const codes=new Set(),fr={};for(let i=0;i<n;i++)for(let j=0;j<i;j++){const x=P[i][0]-P[j][0],y=P[i][1]-P[j][1],X=s[2*i]-s[2*j],Y=s[2*i+1]-s[2*j+1],norm=sq(x,y),h=md(norm),c=mode==='ring'?md(sq(x+5*X,y+5*Y),25):h+5*md((2*x+y)*X+(x+2*y)*Y);codes.add(c);fr[c]=(fr[c]??0)+1}
 if([...codes].filter(c=>c%5===1).join()!=='1')throw Error('unit');cases.push({mode,param:k,slots:codes.size,banks:[1,2,3,4].map(h=>[...codes].filter(c=>c%5===h).length),fr,solution:s})}}
return {a,b,points:P,ring,dimension:vars.length,cases}
}
function recoverUnit(n,holes){
 const mod=x=>(x%5+5)%5,uid=(x,y)=>mod(x)+5*mod(y),xy=Array.from({length:25},(_,i)=>[i%5,i/5|0]);
 const nrm=(x,y)=>x*x+x*y+y*y, bank=(i,j)=>mod(nrm(xy[i][0]-xy[j][0],xy[i][1]-xy[j][1]));
 const bnk=xy.map((_,i)=>xy.map((__,j)=>bank(i,j))),trans=[];
 for(let flip=0;flip<2;flip++)for(let r=0;r<6;r++)for(const [u,v] of xy){const perm=xy.map(([x,y])=>{if(flip)[x,y]=[y,x];for(let k=0;k<r;k++)[x,y]=[-y,x+y];return uid(x+u,y+v)});trans.push(perm)}
 const perp=(a,b)=>a[0]*b[1]-a[1]*b[0],minus=(a,b)=>[a[0]-b[0],a[1]-b[1]],norm=a=>nrm(...a);const tri=[];for(let i=0;i<25;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(bnk[i][j]===1&&bnk[i][k]===1&&bnk[j][k]===1)tri.push([i,j,k]);
 const edge=(i,j)=>Math.min(i,j)*25+Math.max(i,j),allAdj=new Map();for(let f=0;f<tri.length;f++){const t=tri[f];for(let s=0;s<3;s++){const e=edge(t[s],t[(s+1)%3]);if(!allAdj.has(e))allAdj.set(e,[]);allAdj.get(e).push(f)}}
 const triples=tri.map(t=>t.reduce((m,i)=>m|(1<<i),0));const adjacent=tri.map((t,f)=>t.map((a,i)=>{const b=t[(i+1)%3],others=allAdj.get(edge(a,b)).filter(g=>g!==f);if(others.length!==1)throw Error('torus edge');const g=others[0];return [g,tri[g].find(c=>c!==a&&c!==b)]}));
 const visited=new Uint8Array(1<<25),full=(1<<25)-1,hist={},wit={},minimal={},models=[],records=[];
 function physical(mask){let best=0,lb=4,maxes=[0,1,1,1,1],knownHueSets=[];const seen=new Set();for(let f=0;f<tri.length;f++){if(seen.has(f)||(mask&triples[f])!==triples[f])continue;seen.add(f);const t0=tri[f],placed=new Map(t0.map((x,i)=>[x,[[0,0],[1,0],[0,1]][i]])),q=[f];for(let k=0;k<q.length;k++){const t=tri[q[k]];for(let s=0;s<3;s++){const [g,d]=adjacent[q[k]][s];if((mask&triples[g])!==triples[g])continue;const a=placed.get(t[s]),b=placed.get(t[(s+1)%3]),c=placed.get(t[(s+2)%3]),D=[a[0]+b[0]-c[0],a[1]+b[1]-c[1]];if(placed.has(d)&&placed.get(d).join()!==D.join())return {fail:'fold'};placed.set(d,D);if(!seen.has(g)){seen.add(g);q.push(g)}}}
 const A0=xy[t0[0]],A1=xy[t0[1]],A2=xy[t0[2]];
 const reduce=(x,y)=>uid(A0[0]+x*(A1[0]-A0[0])+y*(A2[0]-A0[0]),A0[1]+x*(A1[1]-A0[1])+y*(A2[1]-A0[1]));
 const du=[[1,0],[0,1],[1,-1],[-1,0],[0,-1],[-1,1]];
 for(const [i,[x,y]] of placed)if(reduce(x,y)!==i)return {fail:'residue'};
 let prev=-1;while(prev!==placed.size){prev=placed.size;for(let i=0;i<25;i++){if(!(mask&1<<i)||placed.has(i))continue;
 const anchors=[...placed].filter(([j])=>bnk[i][j]===1);if(anchors.length<2)continue;
 const [_,[x,y]]=anchors[0],opts=du.map(([u,v])=>[x+u,y+v]).filter(([u,v])=>reduce(u,v)===i&&anchors.every(([j,p])=>nrm(u-p[0],v-p[1])===1));if(opts.length>1)throw Error('lift ambiguity');if(!opts.length)return {fail:'circles'};placed.set(i,opts[0]);
 }}
 const vals=[new Set(),new Set(),new Set(),new Set(),new Set()];const valmap=new Map();for(const [i,A] of placed)for(const [j,B] of placed){if(j>=i)continue;const z=norm(minus(A,B)),h=bnk[i][j];if(!z||(h===1&&z!==1)||((z===1)!==(h===1)))return {fail:'unit'};if(valmap.has(z)&&valmap.get(z)!==h)return {fail:'norm'};valmap.set(z,h);vals[h].add(z)}
 if(placed.size===n)return [...placed.values()];for(let h=1;h<=4;h++)maxes[h]=Math.max(maxes[h],vals[h].size);
 for(const [z,h] of valmap){knownHueSets.push([z,h])}best=Math.max(best,placed.size);
 }
 // Every forced triangle here has the identical physical edge length. Its
 // reconstructed norm ratios are consequently independent of its orientation.
 const unions=Array.from({length:5},()=>new Set());for(const [z,h] of knownHueSets)unions[h].add(z);
 for(let i=1;i<5;i++)maxes[i]=Math.max(maxes[i],unions[i].size);lb=maxes.reduce((a,b)=>a+b,0);
 return {best,lb,maxes};
 }

 return physical(full^holes.reduce((z,i)=>z|(1<<i),0));
}
function canonical(points){let C=points;const forms=[];for(let s=0;s<6;s++){for(const A of [C,C.map(([x,y])=>[y,x])]){const x=Math.min(...A.map(p=>p[0])),y=Math.min(...A.map(p=>p[1]));forms.push(A.map(([a,b])=>[a-x,b-y]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(p=>p.join(',')).join(';'))}C=C.map(([x,y])=>[-y,x+y])}return forms.sort()[0]}
function rigidTriangle(tab,P){
 const n=P.length,colors=new Map();for(let i=0;i<n;i++)for(let j=0;j<i;j++){const h=tab[P[i]][P[j]];if(!colors.has(h))colors.set(h,[]);colors.get(h).push([i,j])}
 const guarantees=new Set([...colors.keys()].filter(h=>[...colors.keys()].filter(a=>a%5===h%5).length===2));const sorted=[...colors].filter(([h])=>guarantees.has(h)).sort((a,b)=>b[1].length-a[1].length);let best=0;
 for(const [h,edges] of sorted){const triangles=[],adj=new Map();const key=(i,j)=>Math.min(i,j)*32+Math.max(i,j);
 for(const [i,j] of edges){for(let k=0;k<j;k++)if(tab[P[i]][P[k]]===h&&tab[P[j]][P[k]]===h){const t=[i,j,k];triangles.push(t);for(let s=0;s<3;s++){const a=t[s],b=t[(s+1)%3],c=t[(s+2)%3],e=key(a,b);if(!adj.has(e))adj.set(e,[]);adj.get(e).push(c)}}}
 for(const v of adj.values())if(v.length>2)return {bad:'apices',best};
 const seen=new Set();for(const T of triangles){const tid=t=>[...t].sort((a,b)=>a-b).join();if(seen.has(tid(T)))continue;const xy=new Map(T.map((t,i)=>[t,[[0,0],[1,0],[0,1]][i]])),q=[T];seen.add(tid(T));for(let z=0;z<q.length;z++){const t=q[z];for(let s=0;s<3;s++){const a=t[s],b=t[(s+1)%3],c=t[(s+2)%3];for(const d of adj.get(key(a,b))){if(d===c)continue;const A=xy.get(a),B=xy.get(b),C=xy.get(c),D=[A[0]+B[0]-C[0],A[1]+B[1]-C[1]];if(xy.has(d)&&xy.get(d).join()!==D.join())return {bad:'fold',best};xy.set(d,D);const v=[a,b,d],id=tid(v);if(!seen.has(id)){seen.add(id);q.push(v)}}}}
 
 const sq=(x,y)=>x*x+x*y+y*y;let prior=-1;
 while(prior!==xy.size){prior=xy.size;const known=new Map();for(const [i,[x,y]] of xy)for(const [j,[u,v]] of xy){if(i===j)continue;const k=tab[P[i]][P[j]],d=sq(x-u,y-v);if(!guarantees.has(k))continue;if(known.has(k)&&known.get(k)!==d)return {bad:'partial-unequal',best};known.set(k,d)}
 if(new Set(known.values()).size!==known.size)return {bad:'partial-merge',best};
 for(let i=0;i<n;i++){if(xy.has(i))continue;const refs=[...xy].filter(([j])=>known.has(tab[P[i]][P[j]]));if(refs.length<3)continue;const [r,[x,y]]=refs[0];const d=known.get(tab[P[i]][P[r]]);const lin=refs.slice(1).map(([j,[u,v]])=>[2*(u-x)+v-y,2*(v-y)+u-x,d-known.get(tab[P[i]][P[j]])-sq(x,y)+sq(u,v)]);let found=false;for(let s=0;s<lin.length&&!found;s++)for(let z=0;z<s&&!found;z++){const [a,b,c]=lin[s],[A,B,C]=lin[z],det=a*B-b*A;if(!det)continue;const X=c*B-b*C,Y=a*C-c*A;if(X%det||Y%det)continue;const p=[X/det,Y/det];for(const [j,[u,v]] of refs)if(sq(p[0]-u,p[1]-v)!==known.get(tab[P[i]][P[j]]))return {bad:'trilateration',best};xy.set(i,p);found=true}}
 }
 best=Math.max(best,xy.size);if(xy.size<n)continue;if(new Set([...xy.values()].map(p=>p.join())).size!==n)return {bad:'coincidence',best};
 const hues=new Map();for(const [k,es] of sorted){for(const [i,j] of es){const [x,y]=xy.get(i),[X,Y]=xy.get(j),u=x-X,v=y-Y,D=u*u+u*v+v*v;if(hues.has(k)&&hues.get(k)!==D)return {bad:'nonphysical',best};hues.set(k,D)}}
 const banks=[new Set(),new Set(),new Set(),new Set(),new Set()];for(const [i,[x,y]] of xy)for(const [j,[u,v]] of xy)if(j<i){banks[tab[P[i]][P[j]]%5].add((x-u)**2+(x-u)*(y-v)+(y-v)**2)}if(banks.some(s=>s.size>2))return {bad:'too_many',best};if(new Set(hues.values()).size!==hues.size)return {bad:'distances merge',best};let C=[...xy.values()];const forms=[];for(let s=0;s<6;s++){for(const A of [C,C.map(([x,y])=>[y,x])]){const x=Math.min(...A.map(p=>p[0])),y=Math.min(...A.map(p=>p[1]));forms.push(A.map(([a,b])=>[a-x,b-y]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(p=>p.join(',')).join(';'))}C=C.map(([x,y])=>[-y,x+y])}
 return {best,shape:forms.sort()[0],lengths:[...hues.values()].sort((a,b)=>a-b)};
 }}
 return {best};
}
function parallelRows(tab,P,valid){
 const n=P.length, dig=P.map(i=>[(i%25)%5,Math.floor(i/25)%5]),md=x=>(x%5+5)%5,rows=[];
 function add(a,d,b,c){
 const h=tab[P[a]][P[b]],k=tab[P[a]][P[c]];
 if(!valid.has(h)||!valid.has(k)||tab[P[c]][P[d]]!==h||tab[P[b]][P[d]]!==k)return;
 const [u,v]=[dig[b][0]-dig[c][0],dig[b][1]-dig[c][1]],[x,y]=[dig[d][0]-dig[a][0],dig[d][1]-dig[a][1]];
 if(!md(u*y-v*x))return;const row=Array(n).fill(0);row[a]=row[d]=1;row[b]=row[c]=-1;rows.push(row);
 }
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let l=0;l<k;l++){add(i,j,k,l);add(i,k,j,l);add(i,l,j,k)}
 return rows;
}
function exactRref(rows,n){const gcd=(x,y)=>{x=Math.abs(x);y=Math.abs(y);while(y)[x,y]=[y,x%y];return x};const piv=[];
 function clear(a,b,k){if(!a[k])return a;const g=gcd(a[k],b[k]),u=b[k]/g,v=a[k]/g;let c=a.map((x,l)=>u*x-v*b[l]);if(c.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>1000000000))throw Error('arithmetic bound');const d=c.reduce(gcd,0);return d>1?c.map(x=>x/d):c}
 for(let row of rows){for(const [k,b] of piv)row=clear(row,b,k);const k=row.findIndex(x=>x!==0);if(k<0)continue;if(k>=n)return null;for(let l=0;l<piv.length;l++)piv[l][1]=clear(piv[l][1],row,k);piv.push([k,row]);piv.sort((a,b)=>a[0]-b[0])}
 return piv;
}function rigidParallel(tab,P){
 const n=P.length,colors=new Map();for(let i=0;i<n;i++)for(let j=0;j<i;j++){const h=tab[P[i]][P[j]];if(!colors.has(h))colors.set(h,[]);colors.get(h).push([i,j])}
 const guarantees=new Set([...colors.keys()].filter(h=>[...colors.keys()].filter(a=>a%5===h%5).length===2));const relationRows=parallelRows(tab,P,guarantees);const sorted=[...colors].filter(([h])=>guarantees.has(h)).sort((a,b)=>b[1].length-a[1].length);let best=0;
 for(const [h,edges] of sorted){const triangles=[],adj=new Map();const key=(i,j)=>Math.min(i,j)*32+Math.max(i,j);
 for(const [i,j] of edges){for(let k=0;k<j;k++)if(tab[P[i]][P[k]]===h&&tab[P[j]][P[k]]===h){const t=[i,j,k];triangles.push(t);for(let s=0;s<3;s++){const a=t[s],b=t[(s+1)%3],c=t[(s+2)%3],e=key(a,b);if(!adj.has(e))adj.set(e,[]);adj.get(e).push(c)}}}
 for(const v of adj.values())if(v.length>2)return {bad:'apices',best};
 const seen=new Set();for(const T of triangles){const tid=t=>[...t].sort((a,b)=>a-b).join();if(seen.has(tid(T)))continue;const xy=new Map(T.map((t,i)=>[t,[[0,0],[60,0],[0,60]][i]])),q=[T];seen.add(tid(T));for(let z=0;z<q.length;z++){const t=q[z];for(let s=0;s<3;s++){const a=t[s],b=t[(s+1)%3],c=t[(s+2)%3];for(const d of adj.get(key(a,b))){if(d===c)continue;const A=xy.get(a),B=xy.get(b),C=xy.get(c),D=[A[0]+B[0]-C[0],A[1]+B[1]-C[1]];if(xy.has(d)&&xy.get(d).join()!==D.join())return {bad:'fold',best};xy.set(d,D);const v=[a,b,d],id=tid(v);if(!seen.has(id)){seen.add(id);q.push(v)}}}}
 
 const sq=(x,y)=>x*x+x*y+y*y;let prior=-1;
 while(prior!==xy.size){prior=xy.size;const fixed=relationRows.map(r=>[...r,0,0]);for(const [i,[x,y]] of xy){const rr=Array(n+2).fill(0);rr[i]=1;rr[n]=-x;rr[n+1]=-y;fixed.push(rr)}const piv=exactRref(fixed,n);if(!piv)return {bad:'inconsistent',best};for(const [i,r] of piv){if(r.slice(0,n).filter(x=>x).length!==1)continue;if(r[n]%r[i]||r[n+1]%r[i])continue;xy.set(i,[-r[n]/r[i],-r[n+1]/r[i]])}const known=new Map();for(const [i,[x,y]] of xy)for(const [j,[u,v]] of xy){if(i===j)continue;const k=tab[P[i]][P[j]],d=sq(x-u,y-v);if(!guarantees.has(k))continue;if(known.has(k)&&known.get(k)!==d)return {bad:'partial-unequal',best};known.set(k,d)}
 if(new Set(known.values()).size!==known.size)return {bad:'partial-merge',best};
 for(let i=0;i<n;i++){if(xy.has(i))continue;const pts=[...xy];const refs=pts.filter(([j])=>known.has(tab[P[i]][P[j]]));const lin=[];for(const [j,[x,y]] of pts)for(const [k,[u,v]] of pts)if(k<j){const h=tab[P[i]][P[j]],H=tab[P[i]][P[k]];if(!guarantees.has(h)||!guarantees.has(H))continue;let difference;if(h===H)difference=0;else if(known.has(h)&&known.has(H))difference=known.get(h)-known.get(H);else continue;lin.push([2*(u-x)+v-y,2*(v-y)+u-x,difference-sq(x,y)+sq(u,v)])}let found=false;for(let s=0;s<lin.length&&!found;s++)for(let z=0;z<s&&!found;z++){const [a,b,c]=lin[s],[A,B,C]=lin[z],det=a*B-b*A;if(!det)continue;const X=c*B-b*C,Y=a*C-c*A;if(X%det||Y%det)continue;const p=[X/det,Y/det];for(const [j,[u,v]] of refs)if(sq(p[0]-u,p[1]-v)!==known.get(tab[P[i]][P[j]]))return {bad:'trilateration',best};xy.set(i,p);found=true}}
 }
 best=Math.max(best,xy.size);if(xy.size<n)continue;if(new Set([...xy.values()].map(p=>p.join())).size!==n)return {bad:'coincidence',best};
 const hues=new Map();for(const [k,es] of sorted){for(const [i,j] of es){const [x,y]=xy.get(i),[X,Y]=xy.get(j),u=x-X,v=y-Y,D=u*u+u*v+v*v;if(hues.has(k)&&hues.get(k)!==D)return {bad:'nonphysical',best};hues.set(k,D)}}
 const banks=[new Set(),new Set(),new Set(),new Set(),new Set()];for(const [i,[x,y]] of xy)for(const [j,[u,v]] of xy)if(j<i){banks[tab[P[i]][P[j]]%5].add((x-u)**2+(x-u)*(y-v)+(y-v)**2)}if(banks.some(s=>s.size>2))return {bad:'too_many',best};if(new Set(hues.values()).size!==hues.size)return {bad:'distances merge',best};let C=[...xy.values()];let min=Infinity,anchor,uv;for(const A of C)for(const B of C){const u=B[0]-A[0],v=B[1]-A[1],q=sq(u,v);if(q>0&&q<min){min=q;anchor=A;uv=[u,v]}}const [u,v]=uv;C=C.map(A=>{const x=A[0]-anchor[0],y=A[1]-anchor[1];const a=x*(u+v)+y*v,b=-x*v+y*u;if(a%min||b%min)throw Error('non-lattice similarity');return [a/min,b/min]});const forms=[];for(let s=0;s<6;s++){for(const A of [C,C.map(([x,y])=>[y,x])]){const x=Math.min(...A.map(p=>p[0])),y=Math.min(...A.map(p=>p[1]));forms.push(A.map(([a,b])=>[a-x,b-y]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(p=>p.join(',')).join(';'))}C=C.map(([x,y])=>[-y,x+y])}
 return {best,shape:forms.sort()[0],lengths:[...hues.values()].sort((a,b)=>a-b)};
 }}
 return {best};
}
function sixteenComplete(){
 const T=build('ring'),G=build('tangent'),seen=new Set(),stats={nodes:0},models=new Set(),ringFrequency={},singleHoles=[],lowHist={};
 const R=sixteen('ring'),A=sixteen('tangent');
 if(R.p.length!==30||A.p.length!==8)throw Error('palette coverage');
 for(const p of A.p){if(A.p.some(q=>p!==q&&[0,2,4,6].filter(i=>p[i]!==q[i]||p[i+1]!==q[i+1]).length<2))throw Error('non-isolated tangent palette');
 if(search(G,'tangent',p,'nonaffine',stats,16))throw Error('unclassified tangent correction')}
 for(const p of R.p)search(T,'ring',p,'any',stats,16,null,null,P=>{
 const signature=[...P].sort((a,b)=>a-b).join();if(seen.has(signature))return;seen.add(signature);
 const codes=new Set();for(let i=0;i<16;i++)for(let j=0;j<i;j++)codes.add(T[P[i]][P[j]]);
 if(codes.size!==7&&codes.size!==8)throw Error('unexpected observed budget');
 const result=codes.size===8?rigidTriangle(T,P):rigidParallel(T,P);if(!result.shape||result.best!==16)throw Error('incomplete embedding');
 ringFrequency[codes.size]=(ringFrequency[codes.size]||0)+1;models.add(result.shape);
 });
 const all=representatives(16);let trials=0;
 for(const holes of all.records){const r=unitPortfolios(holes,5);if(r.dimension>5)throw Error('unsearched unit nullspace');trials+=r.cases.length;
 const minimum=Math.min(...r.cases.map(c=>c.slots)),key=Number.isFinite(minimum)?String(minimum):'impossible';lowHist[key]=(lowHist[key]||0)+1;if(minimum>8)continue;
 const actual=recoverUnit(16,holes);if(!Array.isArray(actual)||actual.length!==16)throw Error('unit graph did not fix all sites');
 const shape=canonical(actual);models.add(shape);singleHoles.push({holes,minimum,shape});
 }
 const profiles={};for(const shape of models){const pts=shape.split(';').map(p=>p.split(',').map(Number));const freq={};for(let i=0;i<16;i++)for(let j=0;j<i;j++){
 const a=pts[i][0]-pts[j][0],b=pts[i][1]-pts[j][1],s=a*a+a*b+b*b;if(s%5===0)throw Error('coinciding physical residue sites');freq[s]=(freq[s]||0)+1}
 if(!freq[1]||Object.keys(freq).length>8)throw Error('invalid realized model');const key=Object.keys(freq).length+','+Object.values(freq).filter(x=>x<=16).length;profiles[key]=(profiles[key]||0)+1;
 }
 if(all.total!==2042975||all.records.length!==7090||trials!==300436||singleHoles.length!==8||seen.size!==51000||ringFrequency[7]!==320||ringFrequency[8]!==50680||models.size!==136||profiles['7,3']!==2||profiles['8,4']!==123||profiles['8,5']!==9||profiles['8,6']!==2)throw Error('incomplete sixteen-site census');
 return {literalSupports:all.total,supportOrbits:all.records.length,unitChartAssignments:trials,lowHist,singleHoles,ringPortfolios:R.p.length,tangentPortfolios:A.p.length,ringFrequency,profiles,models:[...models].sort()};
}

console.log(JSON.stringify(sixteenComplete(),null,2));
