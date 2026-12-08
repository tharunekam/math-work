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
function embedded(tab,P){
 const n=P.length,colors=new Map();for(let i=0;i<n;i++)for(let j=0;j<i;j++){const h=tab[P[i]][P[j]];if(!colors.has(h))colors.set(h,[]);colors.get(h).push([i,j])}
 const sorted=[...colors].sort((a,b)=>b[1].length-a[1].length);let best=0;
 for(const [h,edges] of sorted){const triangles=[],adj=new Map();const key=(i,j)=>Math.min(i,j)*32+Math.max(i,j);
 for(const [i,j] of edges){for(let k=0;k<j;k++)if(tab[P[i]][P[k]]===h&&tab[P[j]][P[k]]===h){const t=[i,j,k];triangles.push(t);for(let s=0;s<3;s++){const a=t[s],b=t[(s+1)%3],c=t[(s+2)%3],e=key(a,b);if(!adj.has(e))adj.set(e,[]);adj.get(e).push(c)}}}
 for(const v of adj.values())if(v.length>2)return {bad:'apices',best};
 const seen=new Set();for(const T of triangles){const tid=t=>[...t].sort((a,b)=>a-b).join();if(seen.has(tid(T)))continue;const xy=new Map(T.map((t,i)=>[t,[[0,0],[1,0],[0,1]][i]])),q=[T];seen.add(tid(T));for(let z=0;z<q.length;z++){const t=q[z];for(let s=0;s<3;s++){const a=t[s],b=t[(s+1)%3],c=t[(s+2)%3];for(const d of adj.get(key(a,b))){if(d===c)continue;const A=xy.get(a),B=xy.get(b),C=xy.get(c),D=[A[0]+B[0]-C[0],A[1]+B[1]-C[1]];if(xy.has(d)&&xy.get(d).join()!==D.join())return {bad:'fold',best};xy.set(d,D);const v=[a,b,d],id=tid(v);if(!seen.has(id)){seen.add(id);q.push(v)}}}}
 
 const sq=(x,y)=>x*x+x*y+y*y;let prior=-1;
 while(prior!==xy.size){prior=xy.size;const known=new Map();for(const [i,[x,y]] of xy)for(const [j,[u,v]] of xy){if(i===j)continue;const k=tab[P[i]][P[j]],d=sq(x-u,y-v);if(known.has(k)&&known.get(k)!==d)return {bad:'partial-unequal',best};known.set(k,d)}
 if(new Set(known.values()).size!==known.size)return {bad:'partial-merge',best};
 for(let i=0;i<n;i++){if(xy.has(i))continue;const refs=[...xy].filter(([j])=>known.has(tab[P[i]][P[j]]));if(refs.length<3)continue;const [r,[x,y]]=refs[0];const d=known.get(tab[P[i]][P[r]]);const lin=refs.slice(1).map(([j,[u,v]])=>[2*(u-x)+v-y,2*(v-y)+u-x,d-known.get(tab[P[i]][P[j]])-sq(x,y)+sq(u,v)]);let found=false;for(let s=0;s<lin.length&&!found;s++)for(let z=0;z<s&&!found;z++){const [a,b,c]=lin[s],[A,B,C]=lin[z],det=a*B-b*A;if(!det)continue;const X=c*B-b*C,Y=a*C-c*A;if(X%det||Y%det)continue;const p=[X/det,Y/det];for(const [j,[u,v]] of refs)if(sq(p[0]-u,p[1]-v)!==known.get(tab[P[i]][P[j]]))return {bad:'trilateration',best};xy.set(i,p);found=true}}
 }
 best=Math.max(best,xy.size);if(xy.size<n)continue;if(new Set([...xy.values()].map(p=>p.join())).size!==n)return {bad:'coincidence',best};
 const hues=new Map();for(const [k,es] of sorted){for(const [i,j] of es){const [x,y]=xy.get(i),[X,Y]=xy.get(j),u=x-X,v=y-Y,D=u*u+u*v+v*v;if(hues.has(k)&&hues.get(k)!==D)return {bad:'nonphysical',best};hues.set(k,D)}}
 if(new Set(hues.values()).size!==hues.size)return {bad:'distances merge',best};let C=[...xy.values()];const forms=[];for(let s=0;s<6;s++){for(const A of [C,C.map(([x,y])=>[y,x])]){const x=Math.min(...A.map(p=>p[0])),y=Math.min(...A.map(p=>p[1]));forms.push(A.map(([a,b])=>[a-x,b-y]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(p=>p.join(',')).join(';'))}C=C.map(([x,y])=>[-y,x+y])}
 return {best,shape:forms.sort()[0],lengths:[...hues.values()].sort((a,b)=>a-b)};
 }}
 return {best};
}
function classify(pals,n){const t=build('ring'),stats={nodes:0},counts={},shapes={},partials=[];for(const p of pals)search(t,'ring',p,'any',stats,n,null,null,P=>{const res=embedded(t,P),k=res.bad||res.best;counts[k]=(counts[k]||0)+1;if(res.shape)shapes[res.shape]=(shapes[res.shape]||0)+1;else if(partials.length<6)partials.push({P,res})});return {n,counts,stats,shapes,partials}}
function certifyShapes(all,n){
 const record={sizes:{},insideCenteredHex:0,rare:{}};
 for(const shape of Object.keys(all.shapes)){const P=shape.split(';').map(q=>q.split(',').map(Number));
 const axes=[p=>p[0],p=>p[1],p=>p[0]+p[1]],widths=axes.map(f=>Math.max(...P.map(f))-Math.min(...P.map(f)));
 if(widths.some(x=>x!==4))throw Error('unexpected lattice width');
 let inside=false;for(let a=-1;a<=5;a++)for(let b=-1;b<=5;b++)if(P.every(([x,y])=>Math.max(Math.abs(x-a),Math.abs(y-b),Math.abs(x+y-a-b))<=2))inside=true;
 if(inside)record.insideCenteredHex++;
 const freq={};for(let i=0;i<n;i++)for(let j=0;j<i;j++){const x=P[i][0]-P[j][0],y=P[i][1]-P[j][1];const d=x*x+x*y+y*y;freq[d]=(freq[d]||0)+1}
 if(Object.keys(freq).join()!=='1,3,4,7,9,12,13,16')throw Error('unexpected spectrum');const rare=Object.values(freq).filter(x=>x<=n).length;if(rare!==4)throw Error('unexpected rare count');
 const counts=Object.values(freq).sort((a,b)=>a-b);record.rare[rare]=(record.rare[rare]||0)+1;
 }
 return record;
}
const palettes=[[1,6,2,7,8,18,14,24],[1,6,7,17,18,23,14,24],[1,11,2,7,8,18,19,24],[1,11,7,17,18,23,19,24],[1,16,7,12,3,13,4,9],[1,16,12,22,13,18,4,9],[1,21,7,22,3,8,4,19],[1,21,17,22,3,18,4,19]];
const expected={17:[9384,26,22],18:[1071,5,4],19:[57,1,1]};
for(const n of [17,18,19]){const r=classify(palettes,n),c=certifyShapes(r,n),[lists,shapes,hex]=expected[n];if(Object.keys(r.counts).join()!==String(n)||r.counts[n]!==lists||Object.keys(r.shapes).length!==shapes||c.insideCenteredHex!==hex)throw Error('coverage');console.log(JSON.stringify({n,lists,shapes,hex,models:r.shapes}));}
