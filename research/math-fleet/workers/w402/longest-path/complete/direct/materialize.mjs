// Regenerate concrete witnesses from the already independent byte-wire verifier.
// Witnesses are suggestions, never facts. The direct replay checks every edge.
export function materialize(n,original,verify) {
  const indices=new Map(),perm=[],frequency=[],steps=[],report={pivots:0,reuses:0,need_paths:0,outside_pivots:0};
  function add(row) {
    const key=String.fromCharCode(...row);
    let i=indices.get(key);
    if(i===undefined){i=perm.length;indices.set(key,i);perm.push(row.slice());frequency.push(0);}
    frequency[i]++;return i;
  }
  const observer={
    reuse(id,source,image) {
      report.reuses++;
      steps[id]={source,image:add(image)};
    },
    close(id) {steps[id]={close:true};},
    pivot(id,u,board,marks,observed) {
      report.pivots++;
      const paths=new Set();
      if(n<21) {
        if(u<n) {
          if(observed[u])paths.add(add(observed[u]));
        } else {
          report.outside_pivots++;
          for(let v=0;v<n;v++)if(observed[v])paths.add(add(observed[v]));
        }
      }
      report.need_paths+=paths.size;
      steps[id]={pivot:u,paths:[...paths]};
    }
  };
  verify(n,original,observer);
  const sorted=perm.map((_,i)=>i).sort((i,j)=>frequency[j]-frequency[i]||i-j);
  const renumber=[];
  sorted.forEach((id,i)=>{renumber[id]=i;});
  const wire=[];
  function emit(x){
    do {const b=x%128;x=Math.floor(x/128);wire.push(b+(x?128:0));}while(x);
  }
  for(let id=0;id<steps.length;id++) {
    const s=steps[id];if(!s)throw Error('empty instruction');
    if('source' in s){wire.push(23);emit(id-s.source);emit(renumber[s.image]);}
    else if('close' in s)wire.push(1);
    else {
      const u=s.pivot;
      if(u<n) {
        if(s.paths.length>1)throw Error('inside pivot has duplicate paths');
        wire.push(2+u+(s.paths.length?24:0));
        if(s.paths.length)emit(renumber[s.paths[0]]);
      } else {
        wire.push(50+u);emit(s.paths.length);
        for(const path of s.paths)emit(renumber[path]);
      }
    }
  }
  const bank=[];
  sorted.forEach(id=>{
    const a=perm[id];
    bank.push(a.length);
    let word=0,bits=0;
    for(const v of a){word|=v<<bits;bits+=5;while(bits>=8){bank.push(word&255);word>>>=8;bits-=8;}}
    if(bits)bank.push(word);
  });
  return {wire:Uint8Array.from(wire),bank:Uint8Array.from(bank),entries:perm.length,report};
}
