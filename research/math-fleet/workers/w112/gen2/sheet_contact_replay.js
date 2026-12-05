function checkSheetContacts() {
  const sortFace = f => f.slice().sort((a,b) => a-b);
  const key = f => f.join(",");
  const cmp = (a,b) => {
    for(let i=0;i<Math.min(a.length,b.length);i++) if(a[i]!==b[i]) return a[i]-b[i];
    return a.length-b.length;
  };
  const boundary = f => f.map((_,i) => [f.filter((_,j)=>j!==i), i%2?-1:1]);
  function incident(cells) {
    const rows=new Map();
    cells.forEach((f,j) => boundary(f).forEach(([r,s])=>{
      const k=key(r);
      if(!rows.has(k)) rows.set(k,{r,hits:[]});
      rows.get(k).hits.push([j,s]);
    }));
    return rows;
  }
  function core(n,pieces,start) {
    const simplex=Array.from({length:n+2},(_,i)=>start+i);
    const sphere=new Map(boundary(simplex).map(([r])=>[key(r),r]));
    const holes=[Array.from(sphere.values()).sort(cmp)[0]];
    let next=start+n+2;
    for(let h=1;h<pieces;h++) {
      const taken=new Set(holes.map(key));
      let chamber=Array.from(sphere.values()).filter(f=>!taken.has(key(f))).sort(cmp)[0];
      const old=chamber;
      for(const v of old) {
        sphere.delete(key(chamber));
        for(const [r] of boundary(chamber)) {const f=sortFace([...r,next]);sphere.set(key(f),f);}
        chamber=sortFace([...chamber.filter(w=>w!==v),next++]);
      }
      holes.push(chamber);
    }
    for(const f of holes) sphere.delete(key(f));
    return [Array.from(sphere.values()).sort(cmp),holes,next];
  }
  function sheet(n,word,start) {
    const [center,holes,next]=core(n,word.length,start);
    const rows=incident(center), adj=center.map(()=>[]);
    for(const {hits} of rows.values()) if(hits.length===2) {
      const [[i,s],[j,t]]=hits; adj[i].push([j,-s*t]);adj[j].push([i,-s*t]);
    }
    const orient=[1],q=[0];
    for(let h=0;h<q.length;h++) for(const [j,ratio] of adj[q[h]]) {
      if(orient[j]===undefined) {orient[j]=orient[q[h]]*ratio;q.push(j);}
      if(orient[j]!==orient[q[h]]*ratio) throw Error("bad center orientation");
    }
    if(q.length!==center.length) throw Error("disconnected center");
    const result=center.slice();
    word.forEach(([outer,sign],h)=>{
      const hi=holes[h].slice(), [r,faceSign]=boundary(hi)[0], hits=rows.get(key(r)).hits;
      if(hits.length!==1) throw Error("bad hole");
      const [j,s]=hits[0];
      if(orient[j]*s*faceSign!==sign) [hi[0],hi[1]]=[hi[1],hi[0]];
      for(let k=0;k<outer.length;k++) {
        const low=outer.filter((_,i)=>i!==k), high=hi.filter((_,i)=>i!==k);
        for(let i=0;i<low.length;i++) result.push(sortFace([...low.slice(0,i+1),...high.slice(i)]));
      }
    });
    return [result,next];
  }
  function tree(cells,ground,apex,required="",forbidden="") {
    const parent=cells.map((_,i)=>i), result=[];
    function find(i) {while(i!==parent[i]) {parent[i]=parent[parent[i]];i=parent[i];}return i;}
    const edges=Array.from(incident(cells).values()).filter(({r,hits})=>
      !r.includes(apex)&&Math.max(...r)>=ground&&hits.length===2&&key(r)!==forbidden);
    edges.sort((x,y)=>Number(key(y.r)===required)-Number(key(x.r)===required)||cmp(x.r,y.r));
    for(const {r,hits:[[i],[j]]} of edges) {const a=find(i),b=find(j);if(a!==b){parent[b]=a;result.push(r);}}
    if(result.length!==cells.length-1 || required&&!result.some(r=>key(r)===required)) return null;
    return result;
  }
  function nonbridge(cells,ground,apex) {
    const rows=Array.from(incident(cells).values()).sort((a,b)=>cmp(a.r,b.r));
    for(const {r,hits} of rows) if(r[0]>=ground&&hits.length===2&&tree(cells,ground,apex,"",key(r))) return r;
    throw Error("no nonbridge found");
  }
  function determinant(A) {
    const n=A.length;let sign=1n,den=1n;
    for(let i=0;i<n-1;i++) {
      let j=i;while(j<n&&A[j][i]===0n) j++;
      if(j===n) return 0n;
      if(j!==i) { [A[i],A[j]]=[A[j],A[i]];sign=-sign; }
      const pivot=A[i][i];
      for(let row=i+1;row<n;row++) {
        const c=A[row][i];
        for(let col=i+1;col<n;col++) {
          const value=pivot*A[row][col]-c*A[i][col];
          if(value%den) throw Error("inexact Bareiss pivot");
          A[row][col]=value/den;
        }
        A[row][i]=0n;
      }
      den=pivot;
    }
    return sign*A[n-1][n-1];
  }
  const records=[];
  for(const n of [2,3,4]) {
    const ground=2*(n+1)+1, apex=ground-1, old=[], selected=[], sheets=[];
    let next=ground;
    for(let j=0;j<2;j++) {
      const f=Array.from({length:n+1},(_,i)=>j*(n+1)+i);
      old.push(f);
      const br=boundary(f),u=br[0][0],v=br[2][0];
      selected.push(u,v);
      const U=sortFace([...u,apex]),V=sortFace([...v,apex]);
      const [cells,end]=sheet(n,[[U,1],[U,1],[V,1]],next);
      sheets.push(cells);next=end;
    }
    const first=nonbridge(sheets[0],ground,apex),other=nonbridge(sheets[1],ground,apex);
    const rename=new Map(other.map((v,i)=>[v,first[i]]));
    sheets[1]=sheets[1].map(f=>sortFace(f.map(v=>rename.get(v)??v)));
    const pivot0=tree(sheets[0],ground,apex,key(first)), pivot1=tree(sheets[1],ground,apex,"",key(first));
    const tabs=sheets.map(incident), left=pivot0.filter(r=>tabs[1].has(key(r))),right=pivot1.filter(r=>tabs[0].has(key(r)));
    if(left.length!==1||key(left[0])!==key(first)||right.length!==0||tabs[1].get(key(first)).hits.length!==2) throw Error("physical contact count");
    const pivots=[...pivot0,...pivot1,...selected], cells=[...sheets.flat(),...old],tab=incident(cells);
    if(new Set(pivots.map(key)).size!==pivots.length||new Set(cells.map(key)).size!==cells.length||cells.length!==pivots.length)throw Error("physical multiplicity");
    const matrix=pivots.map(r=>{const row=cells.map(()=>0n);for(const [j,s] of tab.get(key(r)).hits) row[j]=BigInt(s);return row;});
    const d=determinant(matrix);
    if(d!==1n&&d!==-1n) throw Error("not unimodular");
    records.push({dimension:n,vertices:new Set(cells.flat()).size,square_order:cells.length,forward_contacts:left.length,backward_contacts:right.length,cofaces_on_foreign_sheet:2,determinant:Number(d)});
  }
  return records;
}

console.log(JSON.stringify(checkSheetContacts(),null,2));
