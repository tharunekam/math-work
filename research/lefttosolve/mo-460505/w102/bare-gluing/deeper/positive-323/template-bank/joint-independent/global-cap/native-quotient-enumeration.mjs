export function rebuildNativeRows(catalogue, prior, removed, emit = null) {
  const size = 2187;
  const powers = [1,3,9,27,81,243,729];
  const vectors = Array.from({length:size}, (_,x) => powers.map(p=>Math.floor(x/p)%3));
  const neg = vectors.map(xs => xs.reduce((n,x,k) => n+(3-x)%3*powers[k],0));
  const rep = x => Math.min(x,neg[x]);
  function add(a,b) {
    let result=0;
    for(let k=0;k<7;k++) result+=(vectors[a][k]+vectors[b][k])%3*powers[k];
    return result;
  }
  function bose(row,phase) {
    const horizontal = catalogue.rows[row].reduce((n,x)=>3*n+x,0);
    return 3*horizontal + (catalogue.phases[row]+phase)%3;
  }
  const occupied = new Set([1]);
  const bases = catalogue.specification.map(([i,j,k]) => {
    const pts=[bose(i,0),bose(j,0),bose(k,1)];
    const total=add(add(pts[0],pts[1]),pts[2]);
    const axes=[rep(add(pts[1],neg[pts[0]])),rep(add(pts[2],neg[pts[0]])),rep(add(pts[2],neg[pts[1]]))];
    const hole=rep(total);
    for(const point of [...axes,hole]) {
      if(occupied.has(point)) throw Error('shared native projective direction');
      occupied.add(point);
    }
    return {axes,hole,total};
  });
  const output=new Uint8Array(Math.ceil(size*size/8));
  const counts=Array(36).fill(0), originalCounts=Array(36).fill(0);
  for(let support=0;support<bases.length;support++) {
    const {axes,hole,total}=bases[support],base=[...axes,hole];
    const U=[0,...base,...base.map(p=>neg[p])];
    const seen=new Uint8Array(size), templates=[];
    for(const x of U) seen[x]=1;
    for(let x=1;x<size;x++) {
      if(seen[x]) continue;
      const coset=U.map(u=>add(x,u)), outer=coset.map(rep);
      if(new Set(outer).size!==9) throw Error('invalid quotient coset');
      for(const y of coset) { seen[y]=1;seen[neg[y]]=1; }
      if(outer.some(p=>occupied.has(p))) continue;
      for(const v of axes) for(const a of outer) templates.push({v,a,outer});
    }
    templates.sort((p,q)=>p.v-q.v || p.a-q.a);
    const bitmap=Uint8Array.fromBase64(prior[support].survivor_bitmap), gone=removed[support];
    if(templates.length*4!==prior[support].domain) throw Error('original enumeration mismatch on '+support);
    originalCounts[support]=4*templates.length;
    for(const [j,{v,a,outer}] of templates.entries()) {
      const second = [hole,rep(add(hole,a)),rep(add(hole,neg[a]))];
      const third = [a,rep(add(a,v)),rep(add(a,neg[v]))];
      const used = new Set([...axes,...second,...third]);
      const short=outer.filter(d=>!used.has(d));
      if(used.size!==9 || short.length!==4) throw Error('not a ternary quadrangle');
      for(let sa=0;sa<2;sa++) for(let sv=0;sv<2;sv++) {
        const bit=4*j+2*sa+sv;
        if(!(bitmap[bit>>3]&(1<<(bit&7))) || gone.has(bit+1)) continue;
        counts[support]++;
        if(emit) {
          const cells=[...axes.map(d=>[d,total]), ...second.map(d=>[d,sa?neg[a]:a]),
                       ...third.map(d=>[d,sv?neg[v]:v]), ...short.map(d=>[d,0])].sort((p,q)=>p[0]-q[0]);
          emit({support,id:bit+1,space:cells.map(p=>p[0]),short:[...short].sort((a,b)=>a-b),cells});
        }
        for(const [ds,t] of [[axes,total],[second,sa?neg[a]:a],[third,sv?neg[v]:v],[short,0]]) {
          for(const d of ds) {const k=size*d+t;output[k>>3]|=1<<(k&7);}
        }
      }
    }
  }
  return {counts,originalCounts,output};
}
