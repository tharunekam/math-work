// Exact labelled support screen for the six-position degree obstruction.
// Bits index the two-element subsets in lexicographic order.
function verify() {
  const I = [0,1,2,3,4,5];
  const pairs = I.flatMap(i => I.filter(j => i < j).map(j => (1<<i)|(1<<j)));
  const pop = x => { let k=0; while(x){ x &= x-1; k++; } return k; };
  const matchings = [];
  for(let i=0;i<15;i++) for(let j=i+1;j<15;j++) for(let k=j+1;k<15;k++)
    if ((pairs[i]|pairs[j]|pairs[k])===63) matchings.push((1<<i)|(1<<j)|(1<<k));
  function permutations(xs) {
    if (!xs.length) return [[]];
    return xs.flatMap(x => permutations(xs.filter(y=>y!==x)).map(p=>[x,...p]));
  }
  const actions=permutations(I).map(p=>pairs.map(edge=>pairs.indexOf(
    I.reduce((s,i)=>s|((edge>>i&1)<<p[i]),0))));
  const permitted=new Uint8Array(32768); permitted[0]=1;
  const orbits=new Map(); let surviving=0;
  for(let s=1;s<32768;s++){
    const present=pairs.map((_,i)=>i).filter(i=>s>>i&1);
    const k=present.length,t=matchings.filter(m=>(m&s)===m).length;
    if(2*t>k || present.some(i=>!permitted[s^(1<<i)]))continue;
    permitted[s]=1;
    const f=pairs.filter((_,i)=>!(s>>i&1));
    if(I.some(j=>f.filter(x=>x>>j&1).length>2))continue;
    if(f.some(x=>f.some(y=>pop(x&y)===1&&f.includes(x^y))))continue;
    const rep=Math.min(...actions.map(p=>present.reduce((v,i)=>v|(1<<p[i]),0)));
    if(!orbits.has(rep))orbits.set(rep,{support:rep,types:k,matchingTriples:t,orbit:0});
    orbits.get(rep).orbit++;surviving++;
  }
  const shapes=[...orbits.values()].sort((x,y)=>x.support-y.support);
  const targets=[[6654,10,4,45],[6655,11,5,45],[7071,10,5,72],[7100,9,4,60],[7101,10,5,360]];
  if(JSON.stringify(shapes.map(x=>[x.support,x.types,x.matchingTriples,x.orbit]))!==JSON.stringify(targets))throw Error('orbit certification');
  if(surviving!==582||matchings.length!==15||actions.length!==720)throw Error('labelled counts');
  const make=(i,j)=>(1<<i)|(1<<j);
  const coloring=[[make(0,1),make(0,2),make(0,3),make(0,4),make(0,5)],
    [make(1,2),make(1,5),make(2,5)], [make(1,3),make(1,4),make(3,4)]];
  if(coloring.flat().reduce((s,x)=>s|1<<pairs.indexOf(x),0)!==6655||
     coloring.some(C=>C.some(x=>C.some(y=>(x&y)===0))))throw Error('intersecting coloring');
  const weightedIdentities=[
    [[-1,-1, 1,-1, 1, 1],make(2,5),make(0,1),make(0,3)],
    [[-1,-1,-1, 1, 1, 1],make(3,4),make(0,1),make(1,2)]];
  for(const supp of [7071,7101])for(const [j,[coeff,plus,a,b0]] of weightedIdentities.entries()){
    const b=supp===7071&&j===1?make(0,2):b0;
    if(coeff.reduce((x,y)=>x+y,0)!==0)throw Error('constant term');
    for(const [i,edge] of pairs.entries())if(supp>>i&1)
      if(I.reduce((v,j)=>v+coeff[j]*(edge>>j&1),0)!==2*((edge===plus)-(edge===a)-(edge===b)))throw Error('incidence identity');
  }
  for(const support of [7071,7101]){
    const source=make(0,1),triple=matchings.filter(m=>(m&support)===m&&(m>>pairs.indexOf(source)&1));
    if(triple.length!==1 || triple[0]!==[source,make(2,5),make(3,4)].reduce((v,e)=>v|1<<pairs.indexOf(e),0))throw Error('private type');
  }
  return {coordinateOrder:pairs.map(a=>I.filter(i=>a>>i&1).join('')),inputSupports:32768,
    ambientMatchings:matchings.length,permutations:actions.length,surviving,shapes,
    verified:['intersecting partition for both four-cycle shapes','four incidence identities for P6 and wheel','unique matching on type 01 for P6 and wheel']};
}
console.log(JSON.stringify(verify(),null,2));
