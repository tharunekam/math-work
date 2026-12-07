// A square-area remainder may use tiles that never occur in any compatible
// known square. At each other tile either choose one compatible known board
// containing it, or reserve the tile for the single unknown square.
export function smallHighTails(target,boards,maxTiles=22,nodeLimit=100000) {
  const bits=Array.from({length:126},(_,i)=>1n<<BigInt(i));
  const area=bits.map((_,i)=>(i+1)*(i+2));
  const lists=bits.map(b=>boards.filter(m=>m&b));
  const order=Array.from({length:126},(_,i)=>i).sort((a,b)=>lists[a].length-lists[b].length);
  const trail=[],seen=new Set,found=[];
  let nodes=0,limited=false;
  function visit(remaining,reserved,num,minimum) {
    if(nodes>=nodeLimit){limited=true;return;}nodes++;
    let choice=null,pivot=-1;
    for(const i of order){
      const bit=bits[i];if(!(remaining&bit))continue;
      const options=[];
      for(const board of lists[i])if(!(board&~remaining)){
        options.push(board);if(choice&&options.length>=choice.length)break;
      }
      if(!options.length){
        remaining^=bit;reserved|=bit;minimum+=area[i];num++;
        if(num>maxTiles)return;
      }else if(!choice||options.length<choice.length){choice=options;pivot=i;}
    }
    if(!remaining){
      const side=Math.sqrt(minimum);
      if(num<2||side%2||!Number.isInteger(side)||reserved.toString(2).length>=side)return;
      const h=reserved.toString(16);if(seen.has(h))return;seen.add(h);
      found.push({remaining:h,side,count:num,known:trail.map(b=>b.toString(16))});
      return;
    }
    for(const board of choice){
      trail.push(board);visit(remaining^board,reserved,num,minimum);trail.pop();if(limited)return;
    }
    if(num<maxTiles)visit(remaining^bits[pivot],reserved|bits[pivot],num+1,minimum+area[pivot]);
  }
  visit(target,0n,0,0);
  return {nodes,limited,found};
}
