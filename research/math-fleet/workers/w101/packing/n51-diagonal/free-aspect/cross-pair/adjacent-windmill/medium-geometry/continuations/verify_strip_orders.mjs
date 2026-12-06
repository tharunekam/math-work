import {stripOrders} from './strip_orders.mjs';
export function checkOrders(seed=723842,runs=4000){
  function rand(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(seed/2**32*n);}
  let positive=0,negative=0;
  for(let z=0;z<runs;z++){
    const layered=z%2===1,S=layered?9:4+rand(6),H=layered?7:2+rand(4),s=[],on=[];
    function emit(y,w){while(w){const n=1+rand(w);on.push(s.length);s.push([s.length+1,y,n,H-y]);w-=n;}}
    if(layered){
      const dest=[4,4,4,5,5,5,6,6,6];for(let i=8;i>0;i--){const j=rand(i+1);[dest[i],dest[j]]=[dest[j],dest[i]];}
      for(let k=0;k<3;k++){s.push([s.length+1,0,3,k+1]);for(let a=0;a<3;a++)s.push([s.length+1,k+1,1,dest[3*k+a]-(k+1)]);}
      for(let y=4;y<=6;y++)s.push([s.length+1,y,3,7-y]);
    }else{
    emit(0,S);
    for(let y=1;y<H;y++){
      let w=0;for(let i=on.length-1;i>=0;i--)if(rand(3)!==0){const p=s[on[i]];w+=p[2];p[3]=y-p[1];on.splice(i,1);}emit(y,w);
    }
    }
    const board=new Uint16Array(H),full=(1<<S)-1,placed=new Set;
    function rec(){
      let y=0;while(y<H&&board[y]===full)y++;
      if(y===H)return true;
      let x=0;while(board[y]>>x&1)x++;
      for(let i=0;i<s.length;i++){const [,sy,w,h]=s[i];if(placed.has(i)||sy!==y||x+w>S)continue;
        const bits=((1<<w)-1)<<x;let ok=true;
        for(let row=y;row<y+h;row++)if(board[row]&bits){ok=false;break;}
        if(!ok)continue;placed.add(i);for(let row=y;row<y+h;row++)board[row]|=bits;
        if(rec())return true;
        for(let row=y;row<y+h;row++)board[row]^=bits;placed.delete(i);
      }
      return false;
    }
    const reference=rec(),got=stripOrders(s,S,H-1,Infinity);
    if(reference!==(got.status==='realized'))throw Error('cell DFS discrepancy '+JSON.stringify([s,S,H,got]));
    if(reference)positive++;else negative++;
  }
  return {positive,negative};
}
