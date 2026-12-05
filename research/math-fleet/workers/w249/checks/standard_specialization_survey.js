// Exhaust the standard labelings and the independently generated standard-tableau/hook pairs.
function checkStandardSpecialization() {
  let forwardInputs = 0, independentHookPairs = 0;
  const shapes = [[],[1],[4],[1,1,1,1],[3,2],[3,3],[3,2,1],[2,2,2],[4,3],[4,2,1],[3,3,1],[3,2,2]];
  const assert = (test,note) => { if (!test) throw Error(note); };
  const same = (a,b) => a.length===b.length && a.every((v,i)=>v===b[i]);
  for (const shape of shapes) {
    const cells=[];
    for (let j=0;j<(shape[0]||0);j++) for (let i=0;i<shape.length;i++) {
      if (j<shape[i]) cells.push([i,j]);
    }
    const p=cells.length;
    const index=(r,c)=>cells.findIndex(([i,j])=>r===i&&c===j);
    const pos=cells.map(([r,c])=>({r,c, left:index(r,c-1),up:index(r-1,c),right:index(r,c+1), down:index(r+1,c)}));
    const F=(1+Math.max(0,...cells.map(([r,c])=>r+c)))*p, B=(p+2)*p, M=2*(F+B)+shape.length+4;
    const toFine=values=>values.map(r=>M*r);
    const forward=(input,integer)=>{
      const t=input.slice(), hook=Array(p).fill(0);
      for (let start=p-1;start>=0;start--) {
        let a=start;
        while (true) {
          const {right,down}=pos[a], s=t[a], x=right<0?Infinity:t[right], y=down<0?Infinity:t[down];
          if ((integer?s<=x:s<x) && s<y) break;
          const horizontal=integer ? x+1<y : x<y, next=horizontal?right:down;
          t[a]=t[next]+(integer?(horizontal?1:-1):0); t[next]=s; a=next;
        }
        for(let r=pos[start].r;r<pos[a].r;r++) {
          hook[index(r,pos[start].c)]=hook[index(r+1,pos[start].c)]+1;
        }
        hook[index(pos[a].r,pos[start].c)]=pos[start].c-pos[a].c;
      }
      return [t,hook];
    };
    const backward=(output,hooks,integer)=>{
      const t=output.slice(), h=hooks.slice();
      for(let pivot=0;pivot<p;pivot++) {
        const {r,c}=pos[pivot], all=[];
        for(let row=r;index(row,c)>=0;row++) {
          const offset=h[index(row,c)];
          if(offset>0) continue;
          let a=index(row,c-offset); assert(a>=0,'marked cell outside the Young diagram');
          const path=[a], word=[];
          while(a!==pivot) {
            const west=pos[a].c>c ? pos[a].left : -1, upper=pos[a].up;
            assert(west>=0||upper>=0,'truncated inverse');
            const left=west>=0&&(upper<0||(integer ? t[west]-1>t[upper] : t[west]>t[upper]));
            a=left?west:upper; word.push(left?'0':'2');path.push(a);
          }
          all.push([word.reverse().join('')+'1',path]);
        }
        assert(all.length>0,'empty candidate list');
        all.sort((a,b)=>a[0].localeCompare(b[0]));
        const path=all[0][1];
        for(let n=0;n+1<path.length;n++) {
          const a=path[n], b=path[n+1], value=t[a];
          t[a]=t[b]+(integer?(pos[a].r===pos[b].r?-1:1):0);t[b]=value;
        }
        for(let row=pos[path[0]].r;row>r;row--)h[index(row,c)]=h[index(row-1,c)]-1;
        h[pivot]=0;
      }
      assert(h.every(x=>x===0),'residual inverse hook');
      return t;
    };
    const hookBounds=pos.map(({r,c})=>{
      let leg=0; while(index(r+leg+1,c)>=0)leg++;
      return [c+1-shape[r],leg];
    });
    function independentHooks(labels,hook,i) {
      if(i<p) {
        for(let value=hookBounds[i][0];value<=hookBounds[i][1];value++) {
          hook[i]=value;independentHooks(labels,hook,i+1);
        }
        return;
      }
      const ranks=backward(labels,hook,false), coarseReturn=forward(ranks,false);
      assert(same(coarseReturn[0],labels)&&same(coarseReturn[1],hook),'ordinary right inverse');
      const fine=backward(toFine(labels),hook,true), fineReturn=forward(fine,true);
      assert(fine.every((v,j)=>Math.abs(v-M*ranks[j])<=B),'reverse bands');
      assert(same(fineReturn[0],toFine(labels))&&same(fineReturn[1],hook),'bounded right inverse');
      independentHookPairs++;
    }
    function permutations(labels,k) {
      if(k<p) {
        for(let v=1;v<=p;v++) if(!labels.includes(v)) {labels.push(v); permutations(labels,k+1);labels.pop();}
        return;
      }
      const [T,H]=forward(labels,false), [fine,HF]=forward(toFine(labels),true);
      assert(same(H,HF)&&fine.every((v,j)=>Math.abs(v-M*T[j])<=F),'forward bands and hook equality');
      assert(same(backward(T,H,false),labels),'ordinary left inverse');
      assert(same(backward(fine,HF,true),toFine(labels)),'bounded left inverse');
      assert(pos.every(({right,down},i)=>(right<0||T[i]<T[right])&&(down<0||T[i]<T[down])),'ordinary order');
      forwardInputs++;
      if(pos.every(({right,down},i)=>(right<0||labels[i]<labels[right])&&(down<0||labels[i]<labels[down])))
        independentHooks(labels,Array(p),0);
    }
    permutations([],0);
  }
  assert(forwardInputs===independentHookPairs,'two independently enumerated domains');
  return {shapes:shapes.length,forwardInputs,independentHookPairs};
}
console.log(JSON.stringify(checkStandardSpecialization()));
// Expected result: 12 shapes, 22,490 unrestricted labelings, 22,490 independently generated tableau/hook pairs.
