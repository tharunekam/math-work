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
 const freqs=new Int16Array(25),ntrial=5**vars.length;for(let k=ringMode?0:1;k<ntrial;k++){if(ringMode)answer.ringTrials++;else answer.tangentTrials++;let z=k;for(let j=0;j<vars.length;j++){assign[j]=z%5;z=Math.floor(z/5)}if(!ringMode&&assign.find(x=>x!==0)!==1)continue;let distinct=0,mask=0;freqs.fill(0);for(const f of forms){let v=f.B;for(let j=0;j<assign.length;j++)v+=f.coeff[j]*assign[j];const c=f.h+5*(v%5),bit=masks[c];if(!(mask&bit)){mask|=bit;if(++distinct>budget)break}freqs[c]++}
 if(distinct>budget)continue;answer.low++;let thin=0;for(const fr of freqs)if(fr>0&&fr<=n)thin++;if(true)answer.remaining.push({mode,k,thin,freq:[...freqs],normalized:P,corrections:origin.map((v,i)=>md(v+bases.reduce((t,w,j)=>t+w[i]*assign[j],0)))});
 }}
 return answer;
}function fixedBudget(size,budget,cap=9,start=0,stop=Infinity){
 const {records,total}=representatives(size),singleton=Math.max(1,8-budget),extras=[];
 for(let k=0;k<8;k++){const e=[2,3,4].filter((_,j)=>k&(1<<j));if(e.length===singleton-1)extras.push(e)}
 const result={size,budget,singleton,total,orbits:records.length,start,stop:Math.min(stop,records.length),tested:0,dimensions:{},ringTrials:0,tangentTrials:0,low:0,remaining:[],excess:[]};
 for(let ptr=start;ptr<result.stop;ptr++)for(const other of extras){const holes=records[ptr],r=counterCharts(holes,other,budget,cap);result.tested++;result.dimensions[r.dimension]=(result.dimensions[r.dimension]||0)+1;if(r.dimension>cap){result.excess.push({ptr,other,holes,dimension:r.dimension});continue}result.ringTrials+=r.ringTrials;result.tangentTrials+=r.tangentTrials;result.low+=r.low;if(r.remaining.length)result.remaining.push({ptr,other,holes,witnesses:r.remaining})}
 return result;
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
}function embedded(tab,P){
 const n=P.length,colors=new Map();for(let i=0;i<n;i++)for(let j=0;j<i;j++){const h=tab[P[i]][P[j]];if(!colors.has(h))colors.set(h,[]);colors.get(h).push([i,j])}
 const guarantees=new Set(colors.keys());const relationRows=parallelRows(tab,P,guarantees);const sorted=[...colors].filter(([h])=>guarantees.has(h)).sort((a,b)=>b[1].length-a[1].length);let best=0;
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
 const banks=[new Set(),new Set(),new Set(),new Set(),new Set()];for(const [i,[x,y]] of xy)for(const [j,[u,v]] of xy)if(j<i){banks[tab[P[i]][P[j]]%5].add((x-u)**2+(x-u)*(y-v)+(y-v)**2)}if(new Set(hues.values()).size!==hues.size)return {bad:'distances merge',best};let C=[...xy.values()];let min=Infinity,anchor,uv;for(const A of C)for(const B of C){const u=B[0]-A[0],v=B[1]-A[1],q=sq(u,v);if(q>0&&q<min){min=q;anchor=A;uv=[u,v]}}const [u,v]=uv;C=C.map(A=>{const x=A[0]-anchor[0],y=A[1]-anchor[1];const a=x*(u+v)+y*v,b=-x*v+y*u;if(a%min||b%min)throw Error('non-lattice similarity');return [a/min,b/min]});const forms=[];for(let s=0;s<6;s++){for(const A of [C,C.map(([x,y])=>[y,x])]){const x=Math.min(...A.map(p=>p[0])),y=Math.min(...A.map(p=>p[1]));forms.push(A.map(([a,b])=>[a-x,b-y]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(p=>p.join(',')).join(';'))}C=C.map(([x,y])=>[-y,x+y])}
 return {best,shape:forms.sort()[0],lengths:[...hues.values()].sort((a,b)=>a-b)};
 }}
 return {best};
}
function smallModels(list){const table=Array.from({length:625},()=>new Uint8Array(625));const result=[];for(const r of list.remaining)for(const w of r.witnesses){const P=w.normalized.map(([x,y],i)=>x+5*w.corrections[2*i]+25*(y+5*w.corrections[2*i+1]));for(const a of P)for(const b of P){const x=a%25-b%25,y=(a/25|0)-(b/25|0);table[a][b]=(x*x+x*y+y*y)%25}const res=embedded(table,P);result.push({r:r.ptr,other:r.other,...res});}return result}
function lineCircle(P){const n=P.length,Q=([a,b])=>a*a+a*b+b*b;let line=0,circle=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const [x,y]=P[i],[u,v]=P[j];line=Math.max(line,P.filter(([a,b])=>(a-x)*(v-y)===(b-y)*(u-x)).length);for(let k=0;k<j;k++){const [w,z]=P[k],A=u-x,B=v-y,C=Q(P[j])-Q(P[i]),d=w-x,e=z-y,f=Q(P[k])-Q(P[i]),D=A*e-B*d;if(!D)continue;const U=C*e-B*f,V=A*f-C*d;circle=Math.max(circle,P.filter(([a,b])=>D*(Q([a,b])-Q(P[i]))===U*(a-x)+V*(b-y)).length)}}return [line,circle]}function newMate(P,t){
 const q=(x,y)=>x*x+x*y+y*y,n=P.length,labels=new Set();for(let i=0;i<n;i++)for(let j=0;j<i;j++)labels.add(q(P[i][0]-P[j][0],P[i][1]-P[j][1]));const L=[...labels],extra=0,V=P[t],pts=P.filter((_,i)=>i!==t),solutions=new Map();let triples=0,assign=0,sameDigit=0;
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
const budgets={9:4,10:4,11:5,12:5,13:6,14:6,15:7},expected={9:2,10:0,11:3,12:1,13:1,14:0,15:15};
function complete(size){const k=budgets[size],result=fixedBudget(size,k);if(result.excess.length)throw Error('unsearched solutions');for(const row of result.remaining)for(const w of row.witnesses){if(w.mode!=='ring'||w.freq.filter(x=>x).length!==k)throw Error('ambiguous observed slot');}
const models=smallModels(result);if(models.some(m=>m.best!==size||!m.shape))throw Error('incomplete rigidity');const shapes=[...new Set(models.map(m=>m.shape))].sort();if(shapes.length!==expected[size])throw Error('shape census');let pins=0,assignments=0,matched=0;
for(const shape of shapes){const p=shape.split(';').map(x=>x.split(',').map(Number)),D=new Set();for(let i=0;i<size;i++)for(let j=0;j<i;j++){const u=p[i][0]-p[j][0],v=p[i][1]-p[j][1],q=u*u+u*v+v*v;if(!q||q%5===0)throw Error('residue collision');D.add(q)}if(D.size!==k)throw Error('incorrect number of distances');for(let j=0;j<size;j++){const r=newMate(p,j);if(r.solutions.length)throw Error('physical mate');pins++;assignments+=r.assign;matched+=r.sameDigit}}
return {size,budget:k,orbits:result.orbits,tests:result.tested,ring:result.ringTrials,tangent:result.tangentTrials,lowRingModels:models.length,shapes,pins,assignments,matched};}
const size=Number(process.argv[2]||11);if(!budgets[size])throw Error('choose size 9 to 15');console.log(JSON.stringify(complete(size),null,2));
