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
function audit(size) {
  const {records, total} = representatives(size);
  const dimensions = {}, minima = {}, modes = {ring: 0, tangent: 0};
  let smallest = Infinity, witness = null;
  for (const holes of records) {
    const r = unitPortfolios(holes, 4);
    if (r.dimension > 4) throw Error('unsearched nullspace');
    dimensions[r.dimension] = (dimensions[r.dimension] || 0) + 1;
    let local = Infinity;
    for (const trial of r.cases) {
      modes[trial.mode]++;
      local = Math.min(local, trial.slots);
      if (trial.slots < smallest) {
        smallest = trial.slots;
        witness = {holes, normalized: r.points, mode: trial.mode, corrections: trial.solution, banks: trial.banks};
      }
    }
    const key = Number.isFinite(local) ? String(local) : 'impossible';
    minima[key] = (minima[key] || 0) + 1;
  }
  return {size,supports:total,orbits:records.length,dimensions,minima,modes,smallest,witness};
}

const expected = {17:[1081575,3810,10],18:[480700,1732,11],19:[177100,676,12]};
const results = [17,18,19].map(audit);
for (const r of results) if ([r.supports,r.orbits,r.smallest].join() !== expected[r.size].join()) throw Error('exhaustion mismatch');
console.log(JSON.stringify(results,null,2));
