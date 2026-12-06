'use strict';

function assert(value, message) {
  if (!value) throw Error(message);
}

function bitcount(x) {
  x >>>= 0;
  let n = 0;
  for (; x; x = (x & (x - 1)) >>> 0) n++;
  return n;
}

function permutations(a) {
  if (a.length === 0) return [[]];
  return a.flatMap((x,i) =>
    permutations(a.slice(0,i).concat(a.slice(i+1))).map(p=>[x,...p]));
}

function cube(n) {
  const edge = (x,i) => i*2**(n-1)+(x % 2**i)+2**i*Math.floor(x/2**(i+1));
  const rowSize=2**(n-1), N=n*rowSize, V=2**n, squares=[];
  const axes=Array.from({length:n},(_,i)=>i);
  for(let x=0;x<V;x++) for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) {
    if(x & ((1<<i)|(1<<j))) continue;
    const sides=[edge(x,i),edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j)];
    const mask=sides.reduce((u,e)=>u | (1<<e),0)>>>0;
    squares.push({sides,mask});
  }
  const group=[];
  for(const perm of permutations(axes)) {
    const mapVertex=x => axes.reduce((r,i)=>r|(((x>>i)&1)<<perm[i]),0);
    for(let t=0;t<V;t++) {
      const map=[];
      for(let x=0;x<V;x++) for(let i=0;i<n;i++) if(!(x&(1<<i))) {
        map[edge(x,i)]=edge(mapVertex(x)^t,perm[i]);
      }
      group.push(map);
    }
  }
  function transform(H,map) {
    let m=0;
    for(let e=0;e<N;e++) if((H>>>e)&1) m|=1<<map[e];
    return m>>>0;
  }
  return {n,N,V,rowSize,squares,group,transform};
}

function compare(c,H,J,marked) {
  const D=(H^J)>>>0, parent=Array.from({length:c.N},(_,i)=>i);
  const size=Array(c.N).fill(1);
  function find(i) {
    while(parent[i]!==i) {
      parent[i]=parent[parent[i]];
      i=parent[i];
    }
    return i;
  }
  const links=[];
  let markedLinks=0;
  for(const f of c.squares) {
    if((((H|J)&f.mask)>>>0)!==f.mask) continue;
    const a=(H&~J&f.mask)>>>0, b=(J&~H&f.mask)>>>0;
    if(bitcount(a)!==1||bitcount(b)!==1) continue;
    const x=31-Math.clz32(a), y=31-Math.clz32(b);
    if(Math.floor(x/c.rowSize)!==Math.floor(y/c.rowSize)) continue;
    assert(bitcount((x%c.rowSize)^(y%c.rowSize))===1,'parallel row adjacency');
    const rx=find(x),ry=find(y);
    if(rx!==ry) { parent[ry]=rx; size[rx]+=size[ry]; }
    links.push([x,y]);
    if((marked>>>y)&1) markedLinks++;
  }
  const counts=Array(c.N).fill(0);
  for(const [x,y] of links) { assert(find(x)===find(y),'component'); counts[find(x)]++; }
  let largest=0,checked=0;
  for(let e=0;e<c.N;e++) if((D>>>e)&1 && find(e)===e) {
    const s=size[e];
    assert((1n<<BigInt(2*counts[e]))<=BigInt(s)**BigInt(s),'edge isoperimetry');
    largest=Math.max(largest,s);checked++;
  }
  return {links:links.length, markedLinks,largest,checked,diff:bitcount(D)};
}

function census(n,seeds) {
  const c=cube(n), input=seeds ? new Set(seeds.flatMap(H=>c.group.map(g=>
    c.transform(H,g)))) : Array.from({length:2**c.N},(_,H)=>H);
  let accepted=0,images=0,components=0,links=0,largest=0;
  for(const H of input) {
    if(c.squares.some(f=>((H&f.mask)>>>0)===f.mask)) continue;
    const desc=c.squares.map(f=>({f,ones:bitcount((H&f.mask)>>>0)}));
    if(seeds) assert(bitcount(H)===24&&desc.every(z=>z.ones===3),'four-cube maximizer');
    const three=desc.filter(z=>z.ones===3), edgeCount=bitcount(H);
    let marked=desc.filter(z=>z.ones===0).reduce((u,z)=>u|z.f.mask,0)>>>0;
    // Include an independent nonempty mark in examples with no empty faces.
    if(!marked) marked=(~H & 0x55555555)>>>0;
    const weightedDetours=three.filter(z=>(marked&z.f.mask&~H)!==0).length;
    let sum=0,markedSum=0,diff=0;
    for(const map of c.group) {
      const J=c.transform(H,map), stats=compare(c,H,J,marked);
      sum+=stats.links;markedSum+=stats.markedLinks;diff+=stats.diff;
      components+=stats.checked;largest=Math.max(largest,stats.largest);images++;
    }
    assert(4*c.squares.length*sum===c.group.length*three.length**2,'uniform forced-pair count');
    assert(4*c.squares.length*markedSum===c.group.length*three.length*weightedDetours,
      'marked omission link count');
    assert(c.N*diff===2*c.group.length*edgeCount*(c.N-edgeCount),'difference-edge probability');
    links+=sum;accepted++;
  }
  return {dimension:n,inputGraphs:accepted,isometricImages:images,parallelLinks:links,
    integerComponentBounds:components,largestForcedParallelComponent:largest};
}

// Find one seed, then generate its entire isometry orbit in the census.
function fullThreeSeed() {
  const c=cube(4);
  // Enumerate square-perfect matchings: every square has one absent edge.
  const used=Array(c.squares.length).fill(false),faceIds=Array.from({length:c.N},()=>[]);
  c.squares.forEach((f,i)=>f.sides.forEach(e=>faceIds[e].push(i)));
  function visit(omit) {
    const j=used.indexOf(false);
    if(j<0) return (~omit)>>>0;
    for(const e of c.squares[j].sides) {
      if(faceIds[e].some(i=>used[i])) continue;
      faceIds[e].forEach(i=>{used[i]=true;});
      const got=visit((omit|(1<<e))>>>0);
      if(got!==null) return got;
      faceIds[e].forEach(i=>{used[i]=false;});
    }
    return null;
  }
  const result=visit(0);
  assert(result!==null,'attaining seed');
  return result;
}


function complementaryCutCensus(n) {
  const c=cube(n), order=2**c.N, full=new Uint8Array(order), empty=new Uint8Array(order);
  for(let u=0;u<order;u++) for(const {mask} of c.squares) {
    full[u]+=((u&mask)===mask ? 1 : 0);
    empty[u]+=((u&mask)===0 ? 1 : 0);
  }
  const seen=new Uint8Array(order);
  const out={dimension:n,inputIsometryClasses:0,labelledPartners:0,colorings:0,
    admissibleColorings:0,witnessPairsChecked:0,maximumParents:0,maximumChildrenChecked:0,
    preservingImprovements:0,maximumTotalVacancyDrop:0,firstPreservingImprovement:null};
  for(let H=0;H<order;H++) {
    if(full[H]||seen[H]) continue;
    for(const g of c.group) seen[c.transform(H,g)]=1;
    out.inputIsometryClasses++;
    for(let J=0;J<order;J++) {
      if(full[J]) continue;
      out.labelledPartners++;
      const common=H&J,diff=H^J,union=H|J,add=H&diff,remove=J&diff;
      const bothMax=bitcount(H)===(n===2?3:9)&&bitcount(J)===bitcount(H);
      if(bothMax) out.maximumParents++;
      const hard=[],weights=new Map();
      let constant=0;
      for(const {mask} of c.squares) {
        const varying=mask&diff;
        if((mask&union)===mask) {hard.push(varying);continue;}
        if(mask&common) continue;
        if(!varying) {constant+=4;continue;}
        constant+=2;
        const count=bitcount(varying);
        if(count<2) continue;
        for(let u=varying;u;u&=u-1) for(let v=u&(u-1);v;v&=v-1) {
          const pair=(u&-u)|(v&-v);
          weights.set(pair,(weights.get(pair)||0)+(count===2?2:1));
        }
      }
      const terms=[...weights.entries()];
      for(let red=diff;;red=(red-1)&diff) {
        const blue=diff^red,K=common|red,L=common|blue;
        out.colorings++;
        const proper=hard.every(t=>(t&red)&&(t&blue));
        assert(proper===(!full[K]&&!full[L]),'NAE equivalence');
        if(proper) {
          out.admissibleColorings++;
          const switched=red^add, stable=diff^switched;
          // Each selected witness link has identical switch status at its two endpoints.
          for(const t of hard) {
            const part=(t&stable&add)&&(t&stable&remove) ? stable : switched;
            const a=t&part&add, b=t&part&remove;
            assert(a&&b,'a selectable compatible witness');
            const link=(a&-a)|(b&-b);
            assert((link&switched)===0||(link&switched)===link,'link preserves switch class');
            out.witnessPairsChecked++;
          }
          let cut=0;
          for(const [pair,w] of terms) if((pair&red)&&(pair&blue)) cut+=w;
          assert(constant-cut===2*(empty[K]+empty[L]),'integer cut identity');
          if(bothMax) {
            assert(bitcount(K)===bitcount(H)&&bitcount(L)===bitcount(H),'maximum descendant counts');
            out.maximumChildrenChecked+=2;
          }
          const delta=empty[H]+empty[J]-empty[K]-empty[L];
          out.maximumTotalVacancyDrop=Math.max(out.maximumTotalVacancyDrop,delta);
          if(bitcount(K)===bitcount(H)&&bitcount(L)===bitcount(J)&&delta>0) {
            out.preservingImprovements++;
            if(!out.firstPreservingImprovement)
              out.firstPreservingImprovement={H,J,K,L,vacancies:[empty[H],empty[J],empty[K],empty[L]]};
          }
        }
        if(!red) break;
      }
    }
  }
  return out;
}

function faceOverlapChecks() {
  const c=cube(3), q=c.squares.length, G=c.group.length, sizes=Array.from({length:1<<q},(_,u)=>bitcount(u));
  const labels=new Map(c.squares.map((f,i)=>[f.mask,i]));
  const orbit=sizes.map((_,u)=>c.group.map(map=>{
    let v=0;
    for(let i=0;i<q;i++)if(u&(1<<i))v|=1<<labels.get(c.transform(c.squares[i].mask,map));
    return v;
  }));
  let pairs=0,triples=0,twoObservations=0,threeObservations=0;
  for(let a=0;a<orbit.length;a++) {
    for(let b=0;b<orbit.length;b++) {
      const x=sizes[a],y=sizes[b];
      let sum=0,d2=0;
      for(const v of orbit[b]){let z=sizes[a&v];sum+=z;d2+=(q*z-x*y)**2;}
      assert(sum*q===G*x*y,'face-overlap mean');
      assert(2*d2<=G*x*(q-x)*y*(q-y),'Q3 face-overlap variance');
      pairs++;twoObservations+=G;
    }
    const v=sizes[a];let d2=0;
    for(const b of orbit[a])for(const d of orbit[a]) d2+=(q*q*sizes[a&b&d]-v**3)**2;
    assert(2*d2<=G*G*v**3*(q**3-v**3),'three-copy overlap variance');
    triples++;threeObservations+=G*G;
  }
  return {allFaceSetPairs:pairs,twoCopySamples:twoObservations,threeCopyIdenticalMarginals:triples,
    threeCopySamples:threeObservations};
}


function growingCopyChecks(){
 let slotPairs=0,momentBounds=0;
 for(let k=1;k<=8;k++){
  for(let s=0;s<2**k;s++)for(let t=0;t<2**k;t++){
    let supply=bitcount(s),output=0;
    for(let i=0;i<k;i++)if((t&(1<<i))&&supply>0){output|=1<<i;supply--;}
    assert((output&~t)===0&&bitcount(output)===Math.min(bitcount(s),bitcount(t)),'slot allocation');
    assert(bitcount(t^output)===Math.max(0,bitcount(t)-bitcount(s)),'exact target shortage');
    slotPairs++;
  }
  for(let edges=0;edges<=12;edges++){
    let masses=[1n],total=12n**BigInt(k);
    for(let i=0;i<k;i++){
      let next=Array(i+2).fill(0n);
      for(let j=0;j<masses.length;j++){next[j]+=BigInt(12-edges)*masses[j];next[j+1]+=BigInt(edges)*masses[j];}
      masses=next;
    }
    let loss=0n;
    for(let a=0;a<=k;a++)for(let b=0;b<a;b++)loss+=BigInt(a-b)*masses[a]*masses[b];
    // E(T-S)_+/k <= sqrt(p(1-p)/(2k)).
    assert(288n*loss**2n<=BigInt(k*edges*(12-edges))*total**4n,'binomial matching rate');momentBounds++;
  }
 }
 return {maximumCopies:8,slotPairs,binomialMomentBounds:momentBounds};
}


function quadraticTranslationChecks(n) {
  const c = cube(n);
  const axes = Array.from({length:n}, (_,i)=>i);
  const rowMask = axes.map(i => (2**c.rowSize-1) << (i*c.rowSize));
  const parity = rowMask.map((mask,i) => {
    let pattern = 0;
    for(let r=0;r<c.rowSize;r++) if(bitcount(r)%2) pattern |= 1 << (i*c.rowSize+r);
    return pattern;
  });
  const faceByPair = [];
  for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) {
    faceByPair.push({i,j,faces:c.squares.filter(f=>(f.mask&rowMask[i])&&(f.mask&rowMask[j]))});
  }
  let sources=0, maps=0, children=0, multiplicities=0, pairBudgets=0, strictDrops=0;
  for(let H=0;H<2**c.N;H++) {
    if(c.squares.some(f=>(H&f.mask)===f.mask)) continue;
    sources++;
    const translations=c.group.slice(0,c.V).map(m=>c.transform(H,m));
    const densityCounts=rowMask.map(mask=>bitcount(H&mask));
    const bias=densityCounts.map(z=>Math.abs(2*z-c.rowSize)/c.rowSize);
    const B=bias.reduce((a,b)=>a+b,0)/n;
    const anti=translations.map(T=>rowMask.map(mask=>((T^H)&mask)===mask));
    const antiCount=axes.map(i=>anti.filter(row=>row[i]).length);
    const v0=c.squares.filter(f=>!(H&f.mask)).length;
    for(const {i,j,faces} of faceByPair) {
      const V=faces.filter(f=>!(H&f.mask)).length/faces.length;
      const d=Math.max(0,V-(bias[i]+bias[j])/2);
      assert(Math.max(antiCount[i],antiCount[j])/c.V >= 2*d*d,'quadratic pair antiperiod budget');
      pairBudgets++;
    }
    for(const q of [2,4]) {
      const totalMaps=q===2 ? c.V : c.V*c.V;
      const missed=Array(n).fill(0);
      let vacancySum=0;
      for(let id=0;id<totalMaps;id++) {
        maps++;
        const u=id%c.V,v=Math.floor(id/c.V);
        const shifts=q===2 ? [0,u] : [0,u,v,u^v];
        const input=shifts.map(t=>translations[t]);
        const marked=axes.filter(i=>shifts.some(t=>anti[t][i]));
        axes.forEach(i=>{if(!marked.includes(i)) missed[i]++;});
        const output=input.map((T,w)=>{
          let K=T;
          for(const i of marked) K=(K&~rowMask[i]) | ((w&1) ? rowMask[i]^parity[i] : parity[i]);
          return K;
        });
        const vacancies=output.map(K=>{
          axes.forEach(i=>assert(bitcount(K&rowMask[i])===densityCounts[i],'child row density'));
          let zeros=0;
          for(const f of c.squares) {
            assert((K&f.mask)!==f.mask,'child square');
            if(!(K&f.mask)) zeros++;
          }
          children++;
          return zeros;
        });
        assert(vacancies.every(v=>v===vacancies[0]),'common child vacancy');
        for(let e=0;e<c.N;e++) {
          const count=family=>family.reduce((a,G)=>a+((G>>>e)&1),0);
          assert(count(input)===count(output),'physical incidence preservation');
          multiplicities++;
        }
        vacancySum+=vacancies[0];
        if(vacancies[0]<v0) strictDrops++;
      }
      for(const i of axes) {
        assert(missed[i]*(c.V+(q-1)*antiCount[i])<=totalMaps*c.V,'miss probability');
      }
      const excessScaled=Math.max(0,vacancySum*n*c.rowSize-B*n*c.rowSize*totalMaps*c.squares.length);
      const denominator=totalMaps*c.squares.length*n*c.rowSize;
      assert(8*(q-1)*excessScaled**2<=denominator**2,'coordinated vacancy expectation');
    }
  }
  return {n,sources,maps,children,multiplicities,pairBudgets,strictDrops};
}


function sharpMixedPairCheck() {
  const n=11, vertices=1<<n;
  function kept(x,i) {
    const b=k=>(x>>k)&1;
    if(i===0) return (b(2)&b(1))^(b(3)&b(4));
    if(i===1) return (b(5)&b(6))^(b(7)&b(8))^(b(9)&b(10))^(b(3)&b(0))^b(2);
    return bitcount(x&~(1<<i))&1;
  }
  let faces=0, markedFaces=0, markedVacancies=0;
  const retained=[0,0];
  for(let x=0;x<vertices;x++) {
    for(let i=0;i<2;i++) if(!(x&(1<<i))) retained[i]+=kept(x,i);
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) {
      if(x&((1<<i)|(1<<j))) continue;
      const edges=kept(x,i)+kept(x^(1<<j),i)+kept(x,j)+kept(x^(1<<i),j);
      assert(edges<4,'sharp mixed witness square');
      faces++;
      if(i===0&&j===1){markedFaces++; if(!edges)markedVacancies++;}
    }
  }
  assert(retained[0]*8===3*vertices/2&&retained[1]*2===vertices/2,'marked densities');
  assert(64*markedVacancies===9*markedFaces,'sharp mixed pair vacancy');
  return {dimension:n,faces,markedFaces,markedVacancies,retained};
}


function subhalfSlotChecks() {
  let tables=0,offsetPairs=0,childFaces=0;
  for(let q=1;q<=8;q++) {
    const countOptions=Array.from({length:1+Math.floor(q/2)},(_,i)=>i);
    for(const a of countOptions)for(const b of countOptions)
    for(const c of countOptions)for(const d of countOptions) {
      let vacant=0;
      for(let i=0;i<q;i++)for(let j=0;j<q;j++) {
        const sideCounts=[0,0,0,0];
        for(let w=0;w<q;w++) {
          const x=(w+i)%q,y=(w+j)%q;
          const flags=[x<a,x>=q-b,y<c,y>=q-d];
          assert(!(flags[0]&&flags[1])&&!(flags[2]&&flags[3]),'parallel disjointness');
          flags.forEach((f,k)=>{sideCounts[k]+=Number(f);});
          if(!flags.some(Boolean))vacant++;
          childFaces++;
        }
        assert(sideCounts.every((z,k)=>z===[a,b,c,d][k]),'schedule multiplicity');
        offsetPairs++;
      }
      assert(vacant===q*(q-a-b)*(q-c-d),'product vacancy expectation');
      tables++;
    }
  }
  return {tables,offsetPairs,childFaces};
}

console.log(JSON.stringify({format:'forced-parallel-exchange-v1',
  cases:[census(2),census(3),census(4,[fullThreeSeed()])],complementaryColorings:[complementaryCutCensus(2),complementaryCutCensus(3)],faceOverlap:faceOverlapChecks(),manyCopyAllocation:growingCopyChecks(),quadraticTranslations:[quadraticTranslationChecks(2),quadraticTranslationChecks(3)],sharpMixedPair:sharpMixedPairCheck(),subhalfSlots:subhalfSlotChecks()},null,2));
