import assert from 'node:assert/strict';

// Simultaneous independent affine changes of the two normalized residues
// only scale every leading product by the same nonzero scalar.
const p=7, mod=x=>(x%p+p)%p, inv=[0,1,4,5,2,3,6];
function permutations(a,f) {
  if(a.length===p){f(a);return;}
  for(let j=0;j<p;j++)if(!a.includes(j))permutations([...a,j],f);
}
const done=new Set(), reps=[];
permutations([],x=>{
  if(done.has(x.join('')))return;
  reps.push(x);
  for(let a=1;a<p;a++)for(let b=0;b<p;b++)
  for(let c=1;c<p;c++)for(let d=0;d<p;d++){
    const y=[];
    for(let i=0;i<p;i++)y[mod(a*i+b)]=mod(c*x[i]+d);
    done.add(y.join(''));
  }
});
assert.equal(done.size,5040);
assert.equal(reps.length,7);

function paletteFloor(a,b) {
  if(!a||!b)return 0;
  let best=99;
  for(let u=Math.ceil(a/2);u<=a;u++)
  for(let v=Math.ceil(b/2);v<=b;v++){
    const first=Math.min(p,u+v-1);
    const second=(a>u&&b>v)?Math.min(p,(a-u)+(b-v)-1):0;
    best=Math.min(best,first+second);
  }
  return best;
}

const floors=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>paletteFloor(i,j)));
assert.deepEqual(floors.slice(1).map(r=>r.slice(1)),[[1,1,2,2],[1,2,3,3],[2,3,4,4],[2,3,4,5]]);
let total=0,admissible=0,high=0,exhausted=0;
const byMass={},bySlope={},byLine={};
function add(T,k){T[k]=(T[k]??0)+1;}
for(const perm of reps){
  const edges=[];
  for(let i=0;i<p;i++)for(let j=i+1;j<p;j++){
    const dx=mod(j-i),dy=mod(perm[j]-perm[i]);
    edges.push({i,j,product:mod(dx*dy),slope:mod(dy*inv[dx])});
  }
  for(let row=0;row<5**p;row++){
    total++;
    let m=row;
    const sizes=Array.from({length:p},()=>{const c=m%5;m=(m-c)/5;return c;});
    const n=sizes.reduce((a,b)=>a+b,0);
    const pairs=edges.reduce((a,{i,j})=>a+sizes[i]*sizes[j],0);
    if(!n||pairs<=n)continue;
    admissible++;
    const k=Math.floor((pairs-1)/n);if(k>=6)high++;
    const labels=Array(p).fill(0);
    for(const {i,j,product} of edges)labels[product]=Math.max(labels[product],floors[sizes[i]][sizes[j]]);
    const lower=labels.reduce((a,b)=>a+b,0);
    if(lower>k)continue;
    add(byMass,k);
    assert.equal(lower,k); // every product obtains its forced minimum
    let slopeConflict=false,lineConflict=false;
    for(let i=0;i<p;i++){
      if(sizes[i]<2)continue;
      const slopes=new Set();
      const bisector=[];
      for(const e of edges){
        if(e.i!==i&&e.j!==i)continue;
        const j=e.i===i?e.j:e.i;
        if(sizes[j]&&labels[e.product]===1){
          slopes.add(e.slope);bisector.push(j);
        }
      }
      // All these sites lie on one fixed physical perpendicular bisector.
      // Its orients at scale (v,w) have only one slope.
      if(slopes.size>1)slopeConflict=true;
      if(bisector.length>=k+2)lineConflict=true;
    }
    if(slopeConflict){add(bySlope,k);continue;}
    if(lineConflict){add(byLine,k);continue;}
    exhausted++;
  }
}
assert.deepEqual(byMass,{1:69,3:14,4:8});
assert.deepEqual(bySlope,{1:69,3:7,4:8});
assert.deepEqual(byLine,{3:7});
assert.equal(exhausted,0);
console.log(JSON.stringify({reps,floors,total,admissible,high,byMass,bySlope,byLine,uncovered:exhausted},null,2));
