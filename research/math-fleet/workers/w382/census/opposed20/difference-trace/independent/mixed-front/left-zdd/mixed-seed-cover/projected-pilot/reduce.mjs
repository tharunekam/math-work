// A deterministic pilot grows the irreducible two-cut dictionary beyond the twelve largest cases.
export function choosePilot(seeds,sizes,per=1024){
  const hist=new Uint32Array(128),total=8247668;
  for(const w of seeds)hist[sizes.get(w)]++;
  let floor=127,acc=0;while(floor>1&&acc+hist[floor]<per)acc+=hist[floor--];
  const chosen=new Map();let dense=0,i=0,sum=0;
  const add=(w,kind)=>chosen.set(w,(chosen.get(w)||0)|kind);
  for(const w of seeds){const n=sizes.get(w);if(n>floor||(n===floor&&dense<per-acc)){add(w,1);if(n===floor)dense++;}
    const end=sum+n;
    while(i<per&&Math.floor((2*i+1)*total/(2*per))<end){add(w,2);i++;}
    sum=end;
  }
  if(sum!==total||i!==per)throw Error('source population');
  const groups=[...chosen].sort((a,b)=>a[0]-b[0]);
  if(groups.filter(r=>r[1]&1).length!==per||groups.filter(r=>r[1]&2).length!==per)throw Error('strata size');
  return {groups,threshold:floor};
}

export function pilotReductions(groups,positive,cap,physicalCuts,onProgress){
  let failure=0;const observer={begin(){failure=0;},prefix(p,x,y){if(x>=20&&y>=20)failure=p;}};
  const tester=physicalCuts(positive,cap,observer),memo=new Map(),states=new Map();
  function bad(w){let c=memo.get(w);if(c!==undefined)return c;
    c=tester.excludes(w)?0:failure;if(!Number.isInteger(c)||c<0)throw Error('missing physical witness');memo.set(w,c);return c;}
  const bits=w=>{const a=[];for(let k=0;k<45;k++)if(Math.floor(w/2**k)%2)a.push(k);return a;};
  const rows=[];
  for(const [base,kind] of groups){
    if(bad(base))throw Error('starting source failed');
    const baseBits=bits(base),outputs=[];
    for(const order of [baseBits,[...baseBits].reverse()]){
      let w=base;for(const b of order){const a=w-2**b;if(!bad(a))w=a;}
      if(!states.has(w)){
        const witness=bits(w).map(b=>[b,bad(w-2**b)]);if(witness.some(r=>!r[1]))throw Error('nonminimal result');
        states.set(w,witness);
      }
      outputs.push(w);
    }
    rows.push([base,kind,...outputs]);
    if(!(rows.length%256))onProgress?.({bases:rows.length,distinct:states.size,evaluations:memo.size});
  }
  return {rows,states:[...states].sort((a,b)=>a[0]-b[0]),evaluations:memo.size};
}
