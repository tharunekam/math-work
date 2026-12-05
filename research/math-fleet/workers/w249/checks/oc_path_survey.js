// Independent finite checks of the reverse-slide inequalities used in OC*.
// Run with Node or any ECMAScript 2022 runtime. All coordinates are zero-based.
function verifySlideInvariants() {
  let seed = 270482;
  const rand = n => ((seed = (Math.imul(1664525, seed) + 1013904223) >>> 0) % n);
  let reverseMoves = 0, pathsChecked = 0, finished = 0;
  const shapes = [[1],[3],[1,1,1],[3,2],[3,2,1],[4,4,3,2],[6,5,5,4],[8,6,5,3,2]];
  const expect = (ok, why) => { if (!ok) throw Error(why); };
  for (let trial = 0; trial < 6000; trial++) {
    const shape = shapes[trial % shapes.length];
    const width = shape[0], p = shape.reduce((a,b) => a+b, 0);
    const cells = [], at = (r,c) => r >= 0 && r < shape.length && c >= 0 && c < shape[r] ? r*width+c : -1;
    const row = id => Math.floor(id/width), col = id => id%width;
    for (let j=0; j<width; j++) for (let i=0; i<shape.length; i++) {
      if (at(i,j)>=0) cells.push(at(i,j));
    }
    const t = [], h = []; let k = 0;
    for (const a of cells) {
      const i = row(a), j = col(a);
      t[a] = Math.max(1, t[at(i,j-1)] || 0, 1+(t[at(i-1,j)] || 0)) + rand(3);
      k = Math.max(k,t[a]);
      let leg=0;
      while (at(i+leg+1,j)>=0) leg++;
      const arm = shape[i]-j-1;
      h[a] = rand(arm+leg+1)-arm;
    }
    let marked = new Set(), priorColumn = -1;
    for (let ix=0;ix<cells.length;ix++) {
      const pivot=cells[ix], i=row(pivot), j=col(pivot), A=new Set(cells.slice(ix));
      if (priorColumn!==j) {marked=new Set();priorColumn=j;}
      const assertOC = () => {
        for (const z of cells) {
          expect(t[z]<=k && t[z]>=row(z)-j && (marked.has(z)||t[z]>=1+row(z)-j),'OC bounds');
        }
      };
      assertOC();
      const back = start => {
        const path=[start];
        for (let a=start; a!==pivot;) {
          const r=row(a), c=col(a);
          const w=c>j?at(r,c-1):-1, n=at(r-1,c);
          if (r<i || c<j || (w<0 && n<0)) throw Error('candidate outside suffix');
          a=(w>=0 && (n<0 || t[w]-1>t[n]))?w:n;
          path.push(a);
        }
        return path;
      };
      const key = path => {
        let v=''; for(let n=path.length-1;n>0;n--) v+=row(path[n-1])===row(path[n])?'0':'2';
        return v+'1';
      };
      const candidates=cells.filter(a=>col(a)===j && row(a)>=i && h[a]<=0)
        .map(a=>back(at(row(a),j-h[a]))).sort((a,b)=>key(a)<key(b)?-1:key(a)>key(b)?1:0);
      const actual=candidates[0];
      for (const path of candidates) {
        pathsChecked++;
        expect(path.every(z=>A.has(z) && !marked.has(z)),'path intersects preceding west write');
        const tmp=t.slice(), start=path[0], last=path[path.length-1];
        for (let l=0;l+1<path.length;l++) {
          const a=path[l], b=path[l+1], w=row(a)===row(b), old=tmp[a];
          tmp[a]=tmp[b]+(w?-1:1); tmp[b]=old;
          for (const x of A) {
            for (const y of [at(row(x),col(x)+1),at(row(x)+1,col(x))]) {
              if (A.has(y) && x!==b) expect(tmp[x]-row(x)<=tmp[y]-row(y),'reverse moving order');
            }
          }
          for (const x of [at(row(b),col(b)-1),at(row(b)-1,col(b))]) {
            for (const y of [at(row(b),col(b)+1),at(row(b)+1,col(b))]) {
              if (A.has(x)&& A.has(y)) expect(tmp[x]-row(x)-(row(x)===row(b)?1:0)<=tmp[y]-row(y),
                'reverse bridge');
            }
          }
        }
        let z=last;
        for(let moves=0; moves<=p; moves++) {
          const w=at(row(z),col(z)+1), d=at(row(z)+1,col(z));
          if ((w<0 || tmp[z]<=tmp[w]) && (d<0 || tmp[z]<tmp[d])) break;
          const right=w>=0 && (d<0 || tmp[w]+1<tmp[d]), n=right?w:d, value=tmp[z];
          tmp[z]=tmp[n]+(right?1:-1); tmp[n]=value; z=n;
        }
        expect(z===start && cells.every(c=>t[c]===tmp[c]),'forward/inverse replay');
      }
      for (let l=0;l+1<actual.length;l++) {
        reverseMoves++;
        const a=actual[l], b=actual[l+1], w=row(a)===row(b), value=t[a];
        t[a]=t[b]+(w?-1:1);t[b]=value;
        if (w) marked.add(a);
      }
      expect(t[pivot]>=1+i-j && t[pivot]<=k,'pivot signed bounds');
      assertOC();
      for(let r=row(actual[0]);r>i;r--) h[at(r,j)]=h[at(r-1,j)]-1;
      h[pivot]=0;
    }
    expect(cells.every(a=>h[a]===0),'hook reset');
    finished++;
  }
  return {seed:270482,shapes:shapes.length,completeInverseScans:finished,allCandidatePaths:pathsChecked,
    selectedReverseEdges:reverseMoves};
}
const receipt=verifySlideInvariants();
console.log(JSON.stringify(receipt));
// Exact deterministic replay: 6000 complete scans, 102816 candidate paths, 63583 selected reverse edges.
