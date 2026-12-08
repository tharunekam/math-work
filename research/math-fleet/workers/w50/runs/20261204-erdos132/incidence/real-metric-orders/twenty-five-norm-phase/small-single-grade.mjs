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

function counterCharts(holes,extra,budget,cap=9){const md=(x,m=5)=>(x%m+m)%m,H=new Set(holes),S=Array.from({length:25},(_,i)=>i).filter(i=>!H.has(i)),n=S.length,Q=S.map(i=>[i%5,i/5|0]),sq=(x,y)=>x*x+x*y+y*y;
let a,b;outer:for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(md(sq(Q[i][0]-Q[j][0],Q[i][1]-Q[j][1]))===1){a=j;b=i;break outer}
const [u,v]=[Q[b][0]-Q[a][0],Q[b][1]-Q[a][1]],P=Q.map(([x,y])=>{x-=Q[a][0];y-=Q[a][1];return [md(x*(u+v)+y*v),md(-x*v+y*u)]});if(P[b].join()!=='1,0')throw Error('anchors');
const E=[],banks=[[],[],[],[],[]],dim=2*n;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const x=P[i][0]-P[j][0],y=P[i][1]-P[j][1],d=sq(x,y),h=md(d),row=Array(dim+1).fill(0);row[2*i]=2*x+y;row[2*i+1]=x+2*y;row[2*j]=-row[2*i];row[2*j+1]=-row[2*i+1];row[dim]=(d-h)/5;const e={i,j,h,row};E.push(e);banks[h].push(e)}const rows=banks[1].map(e=>e.row.map(x=>md(x)));for(const h of extra){const base=banks[h][0];if(!base)throw Error('absent bank');for(const e of banks[h].slice(1))rows.push(e.row.map((x,k)=>md(x-base.row[k])))}
for(const i of [a,b])for(let j=0;j<2;j++){const r=Array(2*n+1).fill(0);r[2*i+j]=1;rows.push(r)}
const piv=[];let rank=0;for(let i=0;i<2*n;i++){let p=rank;while(p<rows.length&&!rows[p][i])p++;if(p===rows.length)continue;[rows[p],rows[rank]]=[rows[rank],rows[p]];const A=rows[rank],inv=[0,1,3,2,4][A[i]];for(let j=i;j<=2*n;j++)A[j]=md(A[j]*inv);for(let z=0;z<rows.length;z++)if(z!==rank&&rows[z][i]){const k=rows[z][i];for(let j=i;j<=2*n;j++)rows[z][j]=md(rows[z][j]-k*A[j])}piv.push(i);rank++}
const vars=Array.from({length:2*n},(_,i)=>i).filter(i=>!piv.includes(i)),ring=!rows.some(r=>!r.slice(0,-1).some(Boolean)&&r[2*n]);const answer={dimension:vars.length,ring,tangentTrials:0,ringTrials:0,low:0,remaining:[]};if(vars.length>cap)return answer;
 const unitSolution=(part,rad)=>{const w=Array(2*n).fill(0);if(rad!==null)w[vars[rad]]=1;for(let t=0;t<rank;t++)w[piv[t]]=md(-(part?rows[t][2*n]:0)-(rad===null?0:rows[t][vars[rad]]));return w};
 const bases=vars.map((j,r)=>unitSolution(false,r));const scalar=(e,v)=>e.row.slice(0,dim).reduce((a,b,k)=>a+b*v[k],0);const assign=Array(vars.length).fill(0);
 for(const mode of ['ring','tangent']){if(mode==='ring'&&!ring)continue;const ringMode=mode==='ring',origin=unitSolution(ringMode,null);const forms=E.map(e=>{const B=md(scalar(e,origin)+(ringMode?e.row[dim]:0));return {h:e.h,B,coeff:bases.map(w=>md(scalar(e,w)))}});let masks=Array(26).fill(0);for(let q=0;q<25;q++)masks[q]=1<<q;
 const freqs=new Int16Array(25),ntrial=5**vars.length;for(let k=ringMode?0:1;k<ntrial;k++){if(ringMode)answer.ringTrials++;else answer.tangentTrials++;let z=k;for(let j=0;j<vars.length;j++){assign[j]=z%5;z=Math.floor(z/5)}let distinct=0,mask=0;freqs.fill(0);for(const f of forms){let v=f.B;for(let j=0;j<assign.length;j++)v+=f.coeff[j]*assign[j];const c=f.h+5*(v%5),bit=masks[c];if(!(mask&bit)){mask|=bit;if(++distinct>budget)break}freqs[c]++}
 if(distinct>budget)continue;answer.low++;let thin=0;for(const fr of freqs)if(fr>0&&fr<=n)thin++;if(thin<2)answer.remaining.push({mode,k,thin,freq:[...freqs],normalized:P,corrections:origin.map((v,i)=>md(v+bases.reduce((t,w,j)=>t+w[i]*assign[j],0)))});
 }}
 return answer;
}
function singleGrade(size,cap=9,start=0,stop=Infinity){
 const {records,total}=representatives(size),budget=1+Math.floor((size*(size-1)/2-1)/(size+1)),singleton=Math.max(1,8-budget),extras=[];
 for(let k=0;k<8;k++){const e=[2,3,4].filter((_,j)=>k&(1<<j));if(e.length===singleton-1)extras.push(e)}
 const result={size,budget,singleton,total,orbits:records.length,start,stop:Math.min(stop,records.length),tested:0,dimensions:{},ringTrials:0,tangentTrials:0,low:0,remaining:[],excess:[]};
 for(let ptr=start;ptr<result.stop;ptr++)for(const other of extras){const holes=records[ptr],r=counterCharts(holes,other,budget,cap);result.tested++;result.dimensions[r.dimension]=(result.dimensions[r.dimension]||0)+1;if(r.dimension>cap){result.excess.push({ptr,other,holes,dimension:r.dimension});continue}result.ringTrials+=r.ringTrials;result.tangentTrials+=r.tangentTrials;result.low+=r.low;if(r.remaining.length)result.remaining.push({ptr,other,holes,witnesses:r.remaining})}
 return result;
}
const n=Number(process.argv[2] || 13);
if(![11,12,13,14,15].includes(n))throw Error('choose a size from eleven through fifteen');
const out=singleGrade(n,9);
if(out.excess.length||out.remaining.length)throw Error('uncovered chart');
console.log(JSON.stringify(out,null,2));
