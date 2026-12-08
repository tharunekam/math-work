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
function fullRich(mode,B,avoidAffine){const t=build(mode),keyset=new Set(),statistics={nodes:0},hh={},survivors=[],Fhist={};let visits=0;
 for(const s of B)search(t,mode,s.palette,mode==='tangent'&&avoidAffine?'nonaffine':'any',statistics,25,null,null,P=>{visits++;const key=[...P].sort((a,b)=>a-b).join();if(keyset.has(key))return;keyset.add(key);const counts=Array(25).fill(0);for(let i=0;i<25;i++)for(let j=0;j<i;j++)counts[t[P[i]][P[j]]]++;const banks=[1,2,3,4].map(h=>counts.filter((v,k)=>v&&k%5===h).sort((a,b)=>a-b));const choices=banks.map(F=>{const ret=[];if(F.length<=2&&F.every(z=>z>=21))ret.push(2);if(F.length===1||(F.length===2&&(F.some(x=>x>=21&&x<=27)&&F.some(x=>x>=48&&x<=54)))||(F.length===3&&F.every(x=>x<=27&&x>=21)))ret.push(3);return ret});
 const flag=choices.every(x=>x.length)&&choices.some(x=>x.includes(3));const y=banks.map(a=>a.length).sort().join();hh[y]=(hh[y]||0)+1;if(!flag)return;const f=JSON.stringify(banks.map(a=>a.join()).sort());Fhist[f]=(Fhist[f]||0)+1;if(survivors.length<20)survivors.push({P,banks,choices});
 });return {mode,visits,distinct:keyset.size,statistics,hh,Fhist,survivors}}
const results=['ring','tangent'].map(mode=>{const c=cohort([0,3,3,3,3],25,mode),q=fullRich(mode,c.feasible,true);if(c.broad.palettes!==6000||c.feasible.length!==(mode==='ring'?94:616)||q.distinct!==(mode==='ring'?26700:2360)||Object.keys(q.Fhist).length)throw Error('one-extra closure');return {palettes:c.broad,feasible:c.feasible.length,...q};});console.log(JSON.stringify(results,null,2));
