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

console.log(JSON.stringify({format:'forced-parallel-exchange-v1',
  cases:[census(2),census(3),census(4,[fullThreeSeed()])],complementaryColorings:[complementaryCutCensus(2),complementaryCutCensus(3)],faceOverlap:faceOverlapChecks(),manyCopyAllocation:growingCopyChecks()},null,2));
