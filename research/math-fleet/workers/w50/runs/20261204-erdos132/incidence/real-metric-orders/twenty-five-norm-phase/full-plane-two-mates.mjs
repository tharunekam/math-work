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
function cohort(budget,sz,mode) {
 const table=build(mode),opt=[[]],broad={palettes:0,nodes:0},feasible=[];
 for(let h=1;h<=4;h++){const plans=[];
  for(let m=1;m<32;m++){const P=[0,1,2,3,4].filter(i=>m&(1<<i)).map(i=>h+5*i);
   if(P.length===budget[h]&&(h!==1||P.includes(1)))plans.push(P);}
  opt[h]=plans;
 }
 for(const a of opt[1])for(const b of opt[2])for(const c of opt[3])for(const d of opt[4]){
   const palette=[...a,...b,...c,...d];broad.palettes++;
   const W=search(table,mode,palette,'any',broad,sz);if(W)feasible.push({palette,W});
 }
 return {mode,budget,sz,broad,feasible};
}
function extensionLoads(mode,B,n,t,avoidAffine=true){const tab=build(mode),stats={nodes:0};let visits=0,quick=0,possible=0;const buckets={},samples=[];const threshold=n+t+1;const extraLimit=6*t+t*(t-1)/2;
 function cost(F,m){if(F.length>m)return 1e6;function walk(i,left){if(i===F.length)return left===0?0:1e6;let best=1e6;for(let g=1;g<=left-(F.length-i-1);g++)best=Math.min(best,Math.max(0,g*threshold-F[i])+walk(i+1,left-g));return best}return walk(0,m)}
 for(const {palette} of B)search(tab,mode,palette,mode==='tangent'&&avoidAffine?'nonaffine':'any',stats,n,null,null,P=>{visits++;
 const counts=Array(25).fill(0);for(let i=0;i<n;i++)for(let j=0;j<i;j++)counts[tab[P[i]][P[j]]]++;const banks=[1,2,3,4].map(h=>counts.filter((v,k)=>v&&k%5===h%5));const costs=banks.map(F=>[cost(F,2),cost(F,3)]);
 if(costs.some(([a,b])=>Math.min(a,b)>extraLimit)||costs.every(([,b])=>b>extraLimit))return;quick++;
 const digits=P.map(k=>[k%25%5,(k/25|0)%5]);const bnk=digits.map(([x,y])=>digits.map(([u,v])=>(((x-u)**2+2*(y-v)**2)%5)));const degree=bnk.map(rr=>[1,2,3,4].map(h=>rr.filter(x=>x===h).length));let good=false;const chosen=[];
 function choose(i,edge){if(good)return;if(chosen.length===t){if(costs.every(([x,y],h)=>Math.min(x,y)<=edge[h])&&costs.some(([,y],h)=>y<=edge[h]))good=true;return}for(let j=i;j<n&&!good;j++){if(chosen.length>=2&&chosen.at(-1)===j&&chosen.at(-2)===j)continue;const e=edge.map((v,h)=>v+degree[j][h]);for(const k of chosen){const h=bnk[k][j];if(h)e[h-1]++}chosen.push(j);choose(j,e);chosen.pop()}}
 choose(0,[0,0,0,0]);if(!good)return;possible++;const k=banks.map(f=>f.length).sort().join();buckets[k]=(buckets[k]||0)+1;if(samples.length<2)samples.push({P,banks,costs})
 });return {n,t,mode,visits,stats,quick,possible,buckets,samples}}

const n=Number(process.argv[2]||25);if(n!==24&&n!==25)throw Error('choose 24 or 25 digit representatives');const results=['ring','tangent'].map(mode=>{const base=cohort([0,3,3,3,3],n,mode);const r=extensionLoads(mode,base.feasible,n,2);if(r.possible||base.broad.palettes!==6000)throw Error('unexcluded chart');return {palettes:base.broad,feasible:base.feasible.length,...r};});console.log(JSON.stringify(results,null,2));
