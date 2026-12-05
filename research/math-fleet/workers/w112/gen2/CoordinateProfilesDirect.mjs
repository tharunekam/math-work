// Enumerate reduced coordinate profiles of small independent stopping families.
const pop = n => {let c=0;for(;n;n&=n-1)++c;return c;};
function analysis(b,d) {
  const vertices=b+d-1,board=(1<<vertices)-1,R=(1<<(d-1))-1;
  const seed=[R|(1<<(d-1)),R|(1<<d),R|(1<<(d+1))];
  const candidates=[];
  for(let i=1;i<=board;++i)if(pop(i)===d&&!seed.includes(i))candidates.push(i);
  const chosen=[...seed],rd=new Uint16Array(1<<vertices),enc=[];
  const stats={b,d,boards:0,emptyIntersection:0,projectedRank:0,valid:0,witness:null};
  function add(f,i){for(let x=f;x;x&=x-1){const r=f^(x&-x);if(!rd[r])enc.push(r);rd[r]|=1<<i;}}
  function del(f,i,old){for(let x=f;x;x&=x-1)rd[f^(x&-x)]^=1<<i;enc.length=old;}
  seed.forEach(add);
  function rank(rows){
    const basis=Array(b).fill(0);let n=0;
    for(let y of rows){while(y){const j=31-Math.clz32(y);if(basis[j])y^=basis[j];else{basis[j]=y;++n;break;}}}
    return n;
  }
  function verify(){
    ++stats.boards;
    if(chosen.reduce((a,x)=>a&x,board))return;
    ++stats.emptyIntersection;
    const shared=enc.filter(r=>pop(rd[r])>=2);
    if(shared.length<b||rank(shared.map(r=>rd[r]))<b)return;
    ++stats.projectedRank;
    const unique=enc.filter(r=>pop(rd[r])===1);
    const L=unique.slice(),unlifted=[];
    function link(i){
      if(unlifted.length+shared.length-i<b)return false;
      if(i===shared.length){
        if(rank(unlifted)!==b)return false;
        const lower=new Map();
        for(let f of L)for(let x=f;x;x&=x-1){const r=f^(x&-x);lower.set(r,(lower.get(r)||0)+1);}
        if([...lower.values()].some(n=>n===1))return false;
        ++stats.valid;
        stats.witness={facets:[...chosen],link:[...L]};return true;
      }
      unlifted.push(rd[shared[i]]);if(link(i+1))return true;unlifted.pop();
      L.push(shared[i]);if(link(i+1))return true;L.pop();return false;
    }
    return link(0);
  }
  function extend(start,i){
    if(i===b)return verify();
    for(let j=start;j<=candidates.length-(b-i);++j){
      const f=candidates[j],old=enc.length;add(f,i);chosen.push(f);
      if(extend(j+1,i+1))return true;
      chosen.pop();del(f,i,old);
    }
    return false;
  }
  extend(0,3);return stats;
}
const b=Number(process.argv[2]);if(![5,6].includes(b))throw Error("Use degree 5 or 6");
console.log(JSON.stringify(Array.from({length:b-2},(_,i)=>analysis(b,i+2))));
