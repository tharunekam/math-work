/** Enumerate all 40-site boards with fourteen occupied sites at both ends. */
export function enumerateEnds(tails) {
  const bit=Array.from({length:90},(_,i)=>1n<<BigInt(i));
  const full=(1n<<90n)-1n, interior=((1n<<44n)-1n)<<23n;
  const pop=w=>{let n=0;for(;w;w&=w-1n)n++;return n;};
  const lines=[];
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++)lines.push(bit[a]|bit[a+d]|bit[a+2*d]|bit[a+3*d]);
  const boards=[];
  for(const low of tails)for(const high of tails){
    const fixed=BigInt(low)|(BigInt(high)<<67n), rules=[];
    let open=interior;
    for(const edge of lines)if(!(edge&~interior&~fixed)){
      const residual=edge&interior;
      if(!residual)throw Error('inconsistent');
      if(!(residual&(residual-1n)))open&=~residual;
      else rules.push(residual);
    }
    function visit(on,avail,need,edges){
      let forbid=0n;
      for(const e of edges){if(!e)return;if(!(e&(e-1n)))forbid|=e;}
      if(forbid){avail&=~forbid;edges=edges.filter(e=>!(e&forbid));}
      if(!need){boards.push(String(fixed|on));return;}
      if(pop(avail)<need)return;
      let used=0n,spare=pop(avail)-need;const scores=new Map();
      for(const e of edges){
        if(!(e&used)){used|=e;if(--spare<0)return;}
        for(let v=e;v;v&=v-1n){const b=v&-v;scores.set(b,(scores.get(b)??0)+(1<<(2*(4-pop(e)))));}
      }
      let best=avail&-avail,score=0;
      for(const [b,s] of scores)if(s>score){best=b;score=s;}
      visit(on|best,avail^best,need-1,edges.map(e=>e&~best));
      visit(on,avail^best,need,edges.filter(e=>!(e&best)));
    }
    const ordered=[...new Set(rules.filter(e=>!(e&~open)))].sort((a,b)=>pop(a)-pop(b));
    const reduced=[];for(const e of ordered)if(!reduced.some(x=>(x&e)===x))reduced.push(e);
    visit(0n,open,12,reduced);
  }
  if(new Set(boards).size!==boards.length)throw Error('duplicate boards');
  return boards;
}