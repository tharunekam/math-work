import fs from "node:fs";import assert from "node:assert/strict";
const here=new URL("./",import.meta.url), read=f=>JSON.parse(fs.readFileSync(new URL(f,here),"utf8"));
function projectiveScreen(arr,k) {
 const valid=[];
 arr.forEach((m,idx)=>{
  const n=m.n,h=m.k,w=[...m.labelled_upper_triangle].map(Number),D=Array.from({length:n},()=>Array(n).fill(-1)); let t=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=w[t++];
  for(let a=-1;a<h;a++)for(let b of [-1,h-1]){
   if(a===b||b>=0&&a>=b||h-(a>=0)-(b>=0)>k)continue;
   const inside=d=>d===a||d===b;
   const classes=[];for(let i=0;i<n;i++){const C=classes.find(row=>inside(D[row[0]][i]));if(C)C.push(i);else classes.push([i])}
   if(classes.length>4||classes.some(c=>c.length>4))continue;
   const val=new Map(classes.flatMap((c,j)=>c.map(x=>[x,j])));

   let ok=true;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(inside(D[i][j])!==(val.get(i)===val.get(j)))ok=false;
   if(!ok)continue;let cross=classes.reduce((v,c)=>v+c.length*(n-c.length),0)/2;
   if(cross<=k*n)continue;
   valid.push({row:idx,sites:n,base:m.source_L10_index_zero_based,small:a,large:b,children:classes.map(x=>x.length),cross,ratios:m.ratios_key,freq:m.ascending_frequency});
  }
 });return valid;
}
function gram(a,b,c,d,e,f){const u=a+b-d,v=a+c-e,w=b+c-f;return 8*a*b*c+2*u*v*w-2*a*w*w-2*b*v*v-2*c*u*u;}
function lowDegree(P,t){const possible=[];for(const a of P)for(const b of P)for(const c of P)if(a<=b&&b<=c&&!gram(t,t,t,a,b,c))possible.push([a,b,c]);return possible;}
function fifth(){const P=[1,3,7,9],survivors=[];for(const x of P)for(const y of P)for(const z of P)for(const t of P){if(!gram(7,7,x,1,y,z)&&!gram(7,7,x,3,y,t)&&!gram(7,7,x,7,z,t)&&!gram(1,3,y,7,z,t))survivors.push([x,y,z,t]);}return survivors;}

// Independent of the diameter-anchored search. Fix an occurrence of the colour being counted.
function enumerate(palette, target) {
  const m=target, pts=[[0,0],[2*m,0]];
  for (const x of palette) for (const y of palette) {
    const u=x-y+m, v=4*m*x-u*u;
    if (v>=0) {pts.push([u,v]); if(v>0) pts.push([u,-v]);}
  }
  function distance(i,j) {
    const [u,R]=pts[i], [v,S]=pts[j], product=Math.abs(R*S);
    let root=0; while ((root+1)*(root+1)<=product) ++root;
    if (root*root!==product) return -1;
    const numerator=(u-v)**2+Math.abs(R)+Math.abs(S)-2*Math.sign(R*S)*root;
    return numerator%(4*m) ? -1 : numerator/(4*m);
  }
  const D=pts.map((_,i)=>pts.map((_,j)=>distance(i,j)));
  const allowed=new Set(palette), internal=x=>x===4||x===12;
  const bySize={},maxBySize={},witness={};
  function extend(ids,cls,start,marked) {
    const s=ids.length;
    bySize[s]=(bySize[s]||0)+1;
    if(maxBySize[s]===undefined||maxBySize[s]<marked){maxBySize[s]=marked;witness[s]=ids.slice();}
    
    for(let j=start;j<pts.length;++j) {
      const ds=ids.map(i=>D[i][j]);
      if(!ds.every(d=>allowed.has(d))) continue;
      const first=ds.findIndex(internal);
      const c=first<0?1+Math.max(...cls):cls[first];
      if(c>=4||cls.filter(x=>x===c).length>=4)continue;
      if(ds.some((d,l)=>internal(d)!==(cls[l]===c)))continue;
      extend([...ids,j],[...cls,c],j+1,marked+ds.filter(d=>d===target).length);
    }
  }
  extend([0,1],[0,1],2,1);
  return {palette,target,possibleObservers:pts.length-2,targetAnchoredSubsets:Object.values(bySize).reduce((a,b)=>a+b),bySize,maxBySize,witness};
}

const input=read("../../../certificates/small-palette/public-282-embedding-frequency-replay.json"),rows=projectiveScreen(input.rows,4);
assert.deepEqual(rows,read("rich-parents.json"));assert.equal(rows.length,12);
const rational1="(('Q', Fraction(1, 1)), ('Q', Fraction(3, 1)), ('Q', Fraction(4, 1)), ('Q', Fraction(7, 1)), ('Q', Fraction(9, 1)))",rational2=rational1.slice(0,-1)+", ('Q', Fraction(12, 1)))";
for (const u of rows) {
  if(u.ratios===rational1||u.ratios===rational2){assert.equal(u.small,2);assert.equal(u.large,u.ratios===rational1?-1:5);continue;}
  assert([69,83].includes(u.row)&&u.small===2&&u.large===5);
  const ff=[...u.ratios.matchAll(/\(\(Fraction\(1, 1\), Fraction\((-?\d+), 1\), Fraction\((-?\d+), 1\)\), (\d+)\)/g)].map(z=>z.slice(1).map(Number));
  assert.deepEqual(ff[1],[-8,4,1]);assert.deepEqual(ff[4],[-16,16,1]);
}
assert.deepEqual(lowDegree([1,3,4,7,9,12],9),[]);
assert.deepEqual(lowDegree([1,3,4,7,9],4),[]);
assert.deepEqual(lowDegree([1,3,4,9],4),[]);
assert.deepEqual(lowDegree([1,3,7,9],7),[[1,3,7]]);
assert.deepEqual(fifth(),[]);
const audit=enumerate([1,3,4,7,9,12],9);assert.equal(audit.targetAnchoredSubsets,7110);
assert(Object.entries(audit.maxBySize).every(([s,m])=>m<=+s));
console.log(JSON.stringify({models:input.rows.length,combinatorialRows:rows.length,unitNormalizedSquaredPalette:[1,3,4,7,9,12],squareScale:4,independentAnchorCount:audit.targetAnchoredSubsets,dyadicFourBank:"excluded"}));
