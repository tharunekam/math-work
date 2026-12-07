/** Construct a certificate whose leaves have at most 37 available sites or lie
in a listed 38-point board. Every split covers both possible values of one site. */
export function forest(seeds, pairs){
  const bit=Array.from({length:90},(_,i)=>1n<<BigInt(i)),full=(1n<<90n)-1n;
  const rev=w=>bit.reduce((z,b,i)=>w&b?z|bit[89-i]:z,0n);
  const pop=w=>{let n=0;for(;w;w&=w-1n)n++;return n;};
  const lines=[];for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++)lines.push(bit[a]|bit[a+d]|bit[a+2*d]|bit[a+3*d]);
  function possible(on,off){
    let banned=off;
    for(const line of lines){const holes=line&~on;if(!holes)banned|=line;else if(!(holes&(holes-1n)))banned|=holes;}
    return full&~banned;
  }
  function go(on,off,words){
    const allow=possible(on,off);
    if(pop(allow)<=37)return 's';
    const winner=words.findIndex(w=>(w&allow)===allow);
    if(winner>=0)return ['w',winner];
    let best=-1,score=100;
    for(let i=0;i<90;i++)if((bit[i]&allow)&&!(bit[i]&on)){
      const value=pop(possible(on|bit[i],off));
      if(value<score){best=i;score=value;}
    }
    if(best<0)throw Error('counterexample: '+on.toString());
    return [best,go(on,off|bit[best],words),go(on|bit[best],off,words)];
  }
  return pairs.map(row=>{
    const seed=BigInt(seeds[row.i])|rev(BigInt(seeds[row.j]));
    const words=row.answers.map(a=>BigInt(a.word));
    return {left:row.i,right:row.j,seed:seed.toString(),words:words.map(String),tree:go(seed,0n,words)};
  });
}