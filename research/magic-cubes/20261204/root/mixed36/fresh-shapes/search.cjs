"use strict";

function runShapeSearch(options) {
  const {rootBound, gapPointCap, gapBits, gapDepth, shapeCount, pointCap, pointBits, pointDepth, startAt, perGap} = options;
  const cube = x => x*x*x;
  const abs = x => x < 0n ? -x : x;
  function gcd(a,b) {
    a=abs(a); b=abs(b);
    while (b) [a,b]=[b,a%b];
    return a;
  }
  function normalized(v) {
    const divisor=v.reduce(gcd,0n);
    if (!divisor) return null;
    const signed=v.find(x=>x!==0n) < 0n ? -divisor : divisor;
    return v.map(x=>x/signed);
  }
  function cubeRoot(n) {
    if(n<2n) return n;
    let x=1n<<BigInt(Math.ceil(n.toString(2).length/3));
    for(;;) {
      const next=(2n*x+n/(x*x))/3n;
      if(next>=x) return x;
      x=next;
    }
  }
  function coefficient(p,q,c) {
    return c.reduce((sum,ci,i)=>sum+ci*p[i]*p[i]*q[i],0n);
  }
  function chords(c, seeds, cap, height, depth) {
    const list=[], seen=new Set();
    function insert(candidate) {
      if(list.length>=cap) return;
      const p=normalized(candidate);
      if(!p || p.some(x=>abs(x).toString(2).length>height)) return;
      const key=p.join(',');
      if(seen.has(key)) return;
      if(coefficient(p,p,c)!==0n) throw Error('Off-curve point');
      seen.add(key); list.push(p);
    }
    for(const p of seeds) insert(p);
    let previous=0;
    for(let level=0;level<depth && list.length<cap;level++) {
      const end=list.length;
      for(let j=previous;j<end && list.length<cap;j++) {
        const q=list[j];
        const v=[c[1]*q[1]**2n,-c[0]*q[0]**2n,0n];
        const first=coefficient(v,v,c), second=3n*coefficient(v,q,c);
        insert(q.map((value,i)=>first*value-second*v[i]));
        for(let i=0;i<j && list.length<cap;i++) {
          const p=list[i], a=coefficient(p,q,c), b=coefficient(q,p,c);
          insert(p.map((value,k)=>b*value-a*q[k]));
        }
      }
      if(end===list.length) break;
      previous=end;
    }
    return list;
  }
  function equalCubeClass(a,b) {
    const g=gcd(a,b), u=a/g, v=b/g, x=cubeRoot(u), y=cubeRoot(v);
    return cube(x)===u && cube(y)===v ? [x,y] : null;
  }
  function powerMod(a,n,p) {
    let t=1n; a%=p;
    for(;n;n/=2n){if(n%2n)t=t*a%p;a=a*a%p;}
    return t;
  }
  function fingerprint(value) {
    return [7n,13n,19n,31n,37n,43n].map(p=>{
      let unit=value, v=0;
      while(unit%p===0n){v++;unit/=p;}
      return [v%3,String(powerMod(unit,(p-1n)/3n,p))].join('/');
    }).join(',');
  }
  function verifySquare(points) {
    const gaps=points.map(p=>cube(p[1])-cube(p[0]));
    const factors=gaps.map(d=>equalCubeClass(gaps[0],d));
    if(factors.some(f=>!f)) throw Error('Cube-class collision failed exact test');
    const common=factors.reduce((l,f)=>l/gcd(l,f[1])*f[1],1n);
    const grid=points.map((p,i)=>p.map(v=>v*factors[i][0]*(common/factors[i][1])));
    if(grid.some(row=>row.some(x=>x<=0n))) throw Error('Nonpositive entry');
    for(const row of grid) for(let j=1;j<=2;j++)
      if(cube(row[j])-cube(row[0])!==cube(grid[0][j])-cube(grid[0][0])) throw Error('Failed additive grid check');
        const square=grid.map((row,i)=>row.map((_,j)=>grid[(i+j)%3][(i+2*j)%3]));
    const target=square[0].reduce((a,x)=>a+cube(x),0n);
    for(let i=0;i<3;i++) {
      if(square[i].reduce((a,x)=>a+cube(x),0n)!==target) throw Error('Row sum');
      if(square.reduce((a,row)=>a+cube(row[i]),0n)!==target) throw Error('Column sum');
    }
    if(new Set(grid.flat().map(String)).size!==9) return null;
    return {roots:square.map(row=>row.map(String)),lineSum:String(target)};
  }
  const sampleA=[2n,9n,33n], sampleB=[15n,16n,34n];
  if(verifySquare([sampleA,sampleB,sampleA])!==null) throw Error('duplicate test');
  let brokenDetected=false;
  try { verifySquare([sampleA,sampleB,[2n,9n,34n]]); } catch(e) { brokenDetected=e.message==='Failed additive grid check'; }
  if(!brokenDetected) throw Error('corrupt column not rejected');
  const groups=new Map();
  for(let a=1;a<rootBound;a++) for(let b=a+1;b<=rootBound;b++) {
    const n=b**3-a**3;
    if(!groups.has(n)) groups.set(n,[]);
    groups.get(n).push([BigInt(a),BigInt(b),1n]);
  }
  const counts={inputGaps:0,strictlyFreshShapes:0,processedShapes:0,shapePoints:0,positivePoints:0,
    comparedPositivePairs:0,exactCubeRatioTests:0,seedPairRecoveries:0,otherPairs:0,allClassesWithThree:0,triplesWithRepeatedRoot:0,verifiedSquares:0};
  const seenShapes=new Set(), hits=[], sample=[], additional=[];
  const saturatedBound=60000n**3n;
  outer: for(const n of [...groups.keys()].filter(g=>groups.get(g).length>=2).sort((a,b)=>a-b)) {
    counts.inputGaps++;let thisGap=0;
    const G=BigInt(n),c=[-1n,1n,-G];
    const input=[[1n,1n,0n],...groups.get(n)];
    const points=chords(c,input,gapPointCap,gapBits,gapDepth);
    const translations=new Map;
    for(let [x,y,q] of points) {
      if(q<0n){q=-q;x=-x;y=-y;}
      if(!q) continue;
      if(x<0n && y<0n)[x,y]=[-y,-x];
      if(x<=0n || y<=x)continue;
      if(cube(y)-cube(x)!==G*cube(q))throw Error('Bad gap');
      translations.set([x,y,q].join(','),[x,y,q]);
    }
    function byX(a,b){const d=a[0]*b[2]-b[0]*a[2];return d<0n?-1:d>0n?1:0}
    const t=[...translations.values()].sort((a,b)=>{
      if(options.lowHeightFirst){const aa=a.reduce((s,v)=>s>v?s:v),bb=b.reduce((s,v)=>s>v?s:v); if(aa!==bb)return aa<bb?-1:1;}
      return byX(a,b);
    });
    for(let i=0;i<t.length&&thisGap<perGap;i++)for(let j=i+1;j<t.length&&thisGap<perGap;j++)for(let k=j+1;k<t.length&&thisGap<perGap;k++) {
      const v=[t[i],t[j],t[k]].sort(byX),l=v.reduce((l,a)=>l/gcd(l,a[2])*a[2],1n);
      const raw=[0,1].map(c=>v.map(a=>a[c]*(l/a[2])));
      if(new Set(raw.flat().map(String)).size!==6)continue;
      const [P,Q]=raw.map(normalized), d=cube(P[1])-cube(P[0]),e=cube(P[2])-cube(P[0]),g=gcd(d,e);
      const D=d/g,E=e/g,key=D+'/'+E;
      if(E<=saturatedBound||seenShapes.has(key)||[...P,...Q].some(x=>x.toString(2).length>pointBits))continue;
      if(D*(cube(Q[2])-cube(Q[0]))!==E*(cube(Q[1])-cube(Q[0])))throw Error('Shape mismatch');
      seenShapes.add(key);counts.strictlyFreshShapes++;thisGap++;
      if(counts.strictlyFreshShapes<=startAt)continue;
      const coeff=[E-D,-E,D], ps=chords(coeff,[[1n,1n,1n],P,Q],pointCap,pointBits,pointDepth);
      const positive=ps.filter(p=>p[0]>0n&&p[0]<p[1]&&p[1]<p[2]);
      counts.processedShapes++;counts.shapePoints+=ps.length;counts.positivePoints+=positive.length;counts.comparedPositivePairs+=positive.length*(positive.length-1)/2;
      const table=new Map(),seedSet=new Set([P.join(','),Q.join(',')]);let recovered=false;
      for(const row of positive) {
        const value=cube(row[1])-cube(row[0]), code=fingerprint(value), pool=table.get(code)||[];
        let bucket=pool.find(item=>{counts.exactCubeRatioTests++;return equalCubeClass(value,item.value);});
        if(!bucket){bucket={value,rows:[]};pool.push(bucket);table.set(code,pool);}
        for(const old of bucket.rows){
          if(seedSet.has(row.join(',')) && seedSet.has(old.join(',')))recovered=true;
          else {counts.otherPairs++;if(additional.length<4)additional.push({shape:key,rows:[old,row].map(a=>a.map(String))});}
        }
        for(let i=0;i<bucket.rows.length;i++)for(let j=i+1;j<bucket.rows.length;j++){
          counts.allClassesWithThree++;
          const square=verifySquare([bucket.rows[i],bucket.rows[j],row]);
          if(square){counts.verifiedSquares++;hits.push({shape:key,square});}
          else counts.triplesWithRepeatedRoot++;
        }
        bucket.rows.push(row);
      }
      if(!recovered)throw Error('Seed pair missing');
      counts.seedPairRecoveries++;
      if(sample.length<3)sample.push({rowGap:n,shape:key,seedRows:raw.map(r=>r.map(String)),
          primitiveSeedPoints:[P,Q].map(r=>r.map(String)),positivePoints:positive.length});
      if(counts.processedShapes>=shapeCount)break outer;
    }
  }
  return {options,counts,sample,additional,hits};
}

const defaults={
  "rootBound": 375,
  "gapPointCap": 48,
  "gapBits": 92,
  "gapDepth": 5,
  "shapeCount": 2500,
  "pointCap": 96,
  "pointBits": 512,
  "pointDepth": 5,
  "startAt": 0,
  "perGap": 15,
  "lowHeightFirst": true
};
const options=process.argv[2]?{...defaults,...JSON.parse(process.argv[2])}:defaults;
console.log(JSON.stringify(runShapeSearch(options),null,2));
