'use strict';
const {models,range,choose}=require('./pasch-cone-fillings.cjs');
const assert=require('node:assert/strict');
const D=range(3),E=range(15),p=(i,j)=>6+3*i+j;
const bit=x=>1<<x,mask=a=>a.reduce((u,x)=>u|bit(x),0),size=new Uint8Array(32768);
for(let i=1;i<32768;i++)size[i]=1+size[i&(i-1)];
// First three positions are frames on a row point and the column line;
// last three frames are on a column point and the row line.
const faces=[...D.map(i=>[3,4,5,i,...D.map(j=>p(i,j))]),...D.map(j=>[0,1,2,3+j,...D.map(i=>p(i,j))])];
const faceMasks=faces.map(mask),seeds=choose(E,3).map(mask);
function linesAt(role,kind) {
  const a=faces[role],l=[a.slice(0,3),...D.map(i=>[a[i],a[3],a[i+4]])];
  if(kind===4)l.push(a.slice(4));
  if(kind>=1&&kind<=3)l.push([a[kind-1],...D.filter(i=>i!==kind-1).map(i=>a[i+4])]);
  return l.map(mask);
}
const frames=faces.map((_,i)=>range(5).map(s=>linesAt(i,s)));
function inspect(code) {
  const ll=code.flatMap((s,i)=>frames[i][s]);
  const lines=[...new Set(ll)];
  const seen=new Map();let largest=0;
  for(const t of seeds){
    if(faceMasks.some(f=>(f&t)===t))continue;
    let h=t;
    for(;;){
      const old=h;
      for(const l of lines)if(size[l&h]>=2)h|=l;
      if(old===h)break;
    }
    if(seen.has(h))continue;
    seen.set(h,1);largest=Math.max(largest,size[h]);
    for(const f of faceMasks){
      const u=h&f;
      if(size[u]>=4||size[u]===3&&!lines.includes(u))return {fail:true,seed:t,h,face:f};
    }
  }
  return {fail:false,largest};
}
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const encode=c=>c.reduce((h,x)=>5*h+x,0);
const side=(c,rows,cols)=>rows.map(i=>c[i]>=1&&c[i]<=3?cols.indexOf(c[i]-1)+1:c[i]);
function orbit(c){
  const out=new Set();
  for(const r of perms)for(const s of perms){
    const x=side(c.slice(0,3),r,s),y=side(c.slice(3),s,r);
    out.add(encode([...x,...y]));out.add(encode([...y,...x]));
  }
  return out;
}
function classes(){
  const seen=new Set(),ans=[];
  for(let i=0;i<15625;i++){
    if(seen.has(i))continue;
    const code=range(6).map(j=>Math.floor(i/5**(5-j))%5),o=orbit(code);
    for(const j of o)seen.add(j);
    ans.push({code,mult:o.size,...inspect(code)});
  }
  return ans;
}

function exteriorPatterns(code) {
  const lines=[...new Set(code.flatMap((s,i)=>frames[i][s]))];const seen=new Set(),out=[];
  for(const seed of seeds) {
    if(faceMasks.some(f=>(seed&f)===seed))continue;
    let h=seed;
    for(;;){const old=h;for(const l of lines)if(size[h&l]>=2)h|=l;if(old===h)break;}
    if(seen.has(h))continue;
    seen.add(h);
    const pts=E.filter(i=>h&bit(i)), allLines=lines.filter(l=>(h&l)===l).map(l=>E.filter(i=>l&bit(i)));
    for(const [i,f] of faceMasks.entries())if(size[f&h]===2){
      pts.push(15+i);allLines.push([...E.filter(x=>(f&h)&bit(x)),15+i]);
    }
    const actual=E.filter(i=>seed&bit(i)),op=Array.from({length:21},()=>new Int8Array(21).fill(-1));
    for(const t of allLines)for(const x of t)for(const y of t)if(x!==y)op[x][y]=t.find(v=>v!==x&&v!==y);
    const code=[];
    for(let j=1;j<actual.length;j++)for(let i=0;i<j;i++){
      const k=op[actual[i]][actual[j]];if(k<0)continue;
      let z=actual.indexOf(k);
      if(z<0){z=actual.length;actual.push(k);}
      code.push([i,j,z]);
    }
    if(actual.length!==pts.length)throw Error('generation failed');
    out.push({code,n:actual.length,seed,h});
  }
  return out;
}
function termModel(m,triples,pattern){
  if(pattern.n>13)return false;
  for(const t of triples){const a=t.slice();
    let ok=true;for(const [i,j,z] of pattern.code){
      const y=m.op[a[i]][a[j]];
      if(z<a.length){if(a[z]!==y){ok=false;break;}}
      else{if(a.includes(y)){ok=false;break;}a.push(y);}
    }if(ok)return true;
  }
  return false;
}
function extended(cs) {
  const tr=models.map(m=>{const out=[];for(let x=0;x<13;x++)for(let y=0;y<13;y++)if(x!==y)for(let z=0;z<13;z++)if(x!==z&&y!==z&&m.op[x][y]!==z)out.push([x,y,z]);return out;});
  const cache=new Map(), hist={}, rejected=[],onlyOne={},allProfiles=[];
  for(const t of cs)if(!t.fail){
    let score=3,mx=0,first=null,det={};for(const pat of exteriorPatterns(t.code)){
      const key=JSON.stringify(pat.code);let typ=cache.get(key);
      if(typ===undefined){typ=models.reduce((s,m,i)=>s+(termModel(m,tr[i],pat)?1<<i:0),0);cache.set(key,typ);}
      score&=typ;mx=Math.max(mx,pat.n);det[typ]=(det[typ]||0)+1;
      if(!typ&&!first)first=pat;
    }
    if(first)rejected.push({code:t.code,mult:t.mult,first});
    hist[mx]=(hist[mx]||0)+t.mult;
    onlyOne[score]=(onlyOne[score]||0)+t.mult;
    allProfiles.push({code:t.code,mult:t.mult,mx,det});
  }
  return {patterns:cache.size,hist,onlyOne,rejected,allProfiles};
}
function geometryOfFrames() {
  return models.map(m=>{
    const lineCounts={},frameTypes=[0,0,0,0,0];
    for(const l of m.lines){
      const rows=l.map(z=>{const [a,b]=l.filter(x=>x!==z);
        return range(13).filter(p=>!l.includes(p)&&m.op[m.op[a][p]][m.op[b][p]]===z);
      });
      assert.ok(rows.every(r=>r.length===rows[0].length));
      assert.ok(new Set(rows.flat()).size===rows.flat().length);
      const t=rows[0].length;lineCounts[t]=(lineCounts[t]||0)+1;
      for(const [i,r] of rows.entries()){
        const others=l.filter((_,j)=>j!==i);
        assert.ok(choose(r,3).every(([a,b,c])=>m.op[a][b]!==c));
        assert.ok(choose(r,2).every(([a,b])=>!others.includes(m.op[a][b])));
      }
      for(const p of range(13).filter(x=>!l.includes(x))){
        const ids=range(3).filter(i=>rows[i].includes(p));
        const u=l.map(x=>m.op[p][x]),mitre=m.op[u[0]][u[1]]===u[2];
        assert.ok(ids.length+Number(mitre)<=1);
        frameTypes[mitre?4:ids.length?1+ids[0]:0]++;
      }
    }
    return {numberOfLinesByPaschesThroughThem:lineCounts,orderedSevenPointTraceCounts:frameTypes};
  });
}
function reciprocity(rows,columns) {
  for(const z of D)for(const p of D) {
    if(!D.filter(j=>j!==p).every(j=>columns[j]===z+1))continue;
    const [a,b]=D.filter(i=>i!==z);
    if((rows[a]===p+1)!==(rows[b]===p+1))return false;
    const gates=[columns[p]===z+1,rows[a]===4,rows[b]===4];
    if(gates.filter(Boolean).length===2)return false;
  }
  return true;
}
function tripleFloor(n) {
  const roots=2926,total=26*roots-20*n,q=Math.floor(total/roots),r=total%roots;
  const squareSum=(roots-r)*q*q+r*(q+1)*(q+1);
  return 2*(squareSum-13*total-2*(39*(1463-n)+10*n));
}
if(require.main===module) {
  const local=geometryOfFrames(),cs=classes();
  const extra=extended(cs);
  const byMitres=range(7).map(()=>[0,0]);
  for(const t of cs){
    const r=t.code.slice(0,3),c=t.code.slice(3);
    assert.equal(t.fail,!(reciprocity(r,c)&&reciprocity(c,r)));
    byMitres[t.code.filter(x=>x===4).length][Number(t.fail)]+=t.mult;
  }
  assert.equal(cs.length,322);
  assert.equal(cs.filter(t=>t.fail).reduce((s,t)=>s+t.mult,0),3804);
  assert.equal(extra.patterns,25);assert.equal(extra.rejected.length,0);
  assert.deepEqual(extra.hist,{6:1,7:3216,8:8604});
  assert.deepEqual(extra.onlyOne,{2:30,3:11791});
  const floors=range(1464).map(tripleFloor);
  assert.equal(Math.min(...floors),222376);
  console.log(JSON.stringify({lineAndTraceCounts:local,labeledSignatures:15625,symmetryClasses:cs.length,
    excludedClasses:cs.filter(t=>t.fail).length,excludedSignatures:3804,survivingSignatures:11821,
    passingAndFailingByNumberOfOppositeFaces:byMitres,allCoreClosuresEquivalentToBothReciprocityLaws:true,
    distinctGenerationTraces:extra.patterns,largestOutsideCoreSeedHulls:extra.hist,
    signaturesWhoseEveryOutsideHullEmbedsInEachModel:extra.onlyOne[3],
    signaturesNeedingANoncyclicOutsideHull:extra.onlyOne[2],
    forcedNoncyclicClassRepresentatives:extra.allProfiles.filter(t=>t.det[2]).map(t=>[t.code,t.mult]),
    remainingSingleHullEmbeddingFailures:extra.rejected.length,tripleFlagsByEndpoint:[floors[0],floors[1463]]},null,2));
}
