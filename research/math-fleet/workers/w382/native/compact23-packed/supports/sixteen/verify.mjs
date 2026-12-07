/** Independently test the exact propositions of every concrete leaf using the 1305 physical rows. */
export function verifyCover(data) {
  const seed=BigInt(data.seed),half=(1n<<45n)-1n,board=(1n<<90n)-1n;
  const positions=Array.from({length:90},(_,i)=>1n<<BigInt(i));
  const rows=[];
  for(let a=0;a<90;a++)for(let step=1;a+3*step<90;step++)
    rows.push(positions[a]|positions[a+step]|positions[a+2*step]|positions[a+3*step]);
  if(rows.length!==1305)throw Error('physical domain differs');
  const pop=w=>{let k=0;while(w){w&=w-1n;k++;}return k;};
  const clean=w=>rows.every(e=>(e&w)!==e);
  const words=data.words.map(x=>seed|BigInt(x)<<45n);
  const used=new Set();let caps=0,splits=0,hits=0;
  for(const w of words) {
    if(!clean(w)||pop(w>>45n)!==data.wanted)throw Error('invalid claimed maximizer');
    for(let i=45;i<90;i++)if(!(w&positions[i])&&clean(w|positions[i]))throw Error('permitted insertion');
  }
  function check(t,on,off) {
    if(t.hit!==undefined){
      if(!words[t.hit]||(on&words[t.hit])!==words[t.hit])throw Error('unestablished hit');
      used.add(t.hit);hits++;return;
    }
    if(t.site!==undefined){
      const i=t.site,b=positions[i];
      if(i<45||i>=90||(b&(on|off)))throw Error('invalid fork');
      splits++;check(t.no,on,off|b);check(t.yes,on|b,off);return;
    }
    caps++;
    const pool=BigInt(t.pool);
    for(let i=0;i<90;i++)if(!(positions[i]&(off|pool))&&clean(on|positions[i]))throw Error('unsound geometric exclusion');
    let usedSites=0n;
    for(const group of t.groups){
      const mask=group.reduce((w,i)=>w|positions[i],0n);
      if((mask&~pool)||(usedSites&mask)||clean(on|mask))throw Error('invalid transversal');
      usedSites|=mask;
    }
    if(pop(pool)>pop(seed)+data.wanted-1+t.groups.length)throw Error('unsafe leaf budget');
  }
  check(data.tree,seed,half^seed);
  if(hits!==data.hits||splits!==data.branches||caps!==data.leaves||used.size!==words.length)throw Error('incomplete coverage');
  return {rows:rows.length,hits,splits,caps,words:words.length};
}
