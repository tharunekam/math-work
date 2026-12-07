/** Verify that every supermask of each exact positive footprint is accepted. */
export function positiveSupermasks(fp) {
  const nodes=[null,null];
  for(let k=0;k<fp.levels.length;k++)for(const [a,b]of fp.levels[k])nodes.push([k,a,b]);
  const root=nodes.length-1,seen=new Map(),byLevel=new Uint32Array(22);
  let visits=0;
  function all(id,fixed) {
    visits++;
    if(id<2)return Boolean(id);
    const [k,no,yes]=nodes[id],bit=2**k;
    fixed&=2*bit-1;
    const key=fixed*32768+id;
    if(seen.has(key))return seen.get(key);
    const ok=((fixed&bit)!==0||all(no,fixed))&&all(yes,fixed);
    seen.set(key,ok);byLevel[k]++;return ok;
  }
  for(const [p]of fp.yes)if(!all(root,p))throw Error('missing supermask of '+p);
  return {positives:fp.yes.length,distinct:seen.size,visits,byLevel:[...byLevel]};
}
