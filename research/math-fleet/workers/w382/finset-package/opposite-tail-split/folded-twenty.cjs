'use strict';
const {halfRows,columns,fixedTrie}=require('./enumerate.cjs');
function foldedTwenty(){
  const seen=new Set(),clauses=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    const pair=[0,0];
    for(let j=0;j<4;j++){
      const x=a+j*d,y=Math.min(x,89-x);pair[y%2]|=1<<(y>>1);
    }
    const key=pair.join(',');if(!seen.has(key)){seen.add(key);clauses.push(pair);}
  }
  const unary=[0,1].map(i=>clauses.filter(pair=>!pair[1-i]).map(pair=>pair[i]));
  const cross=clauses.filter(pair=>pair[0]&&pair[1]);
  const counts=[],boards=[];
  for(let even=7;even<=14;even++){
    const classes=[halfRows(23,even),halfRows(22,20-even)].map((arr,i)=>arr.filter(w=>unary[i].every(c=>(c&w)!==c)));
    const f=Number(classes[0].length>classes[1].length),rows=classes[f],other=classes[1-f];
    if(!rows.length||!other.length){counts.push([even,rows.length,other.length,0,0]);continue;}
    const planes=columns(other,22+f),all=(1n<<BigInt(other.length))-1n,guards=new Map();
    for(const pair of cross){
      let blocked=all;
      for(let v=pair[1-f];v;v&=v-1)blocked&=planes[31-Math.clz32(v&-v)];
      guards.set(pair[f],(guards.get(pair[f])||0n)|blocked);
    }
    const ordered=[...guards].sort((a,b)=>a[0]-b[0]);
    let nodes=0,words=0;
    function walk(t,prev,choices){
      nodes++;
      for(const [req,bad]of ordered)if((t.word&req)===req&&(prev&req)!==req){choices&=~bad;if(!choices)return;}
      if(t.a){walk(t.a,t.word,choices);walk(t.b,t.word,choices);return;}
      const hex=choices.toString(16);for(let end=hex.length,off=0;end>0;end-=8,off+=32){
        let v=parseInt(hex.slice(Math.max(end-8,0),end),16)>>>0;
        while(v){const j=off+31-Math.clz32(v&-v);v=(v&(v-1))>>>0;
          const h=[];h[f]=t.word;h[1-f]=other[j];let board=0n;
          for(let i=0;i<45;i++)if((h[i%2]>>(i>>1))&1)board|=(1n<<BigInt(i))|(1n<<BigInt(89-i));
          for(let d=1n;3n*d<90n;d++)if(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)))throw Error('folding discrepancy');
          boards.push(board.toString());words++;
        }
      }
    }
    walk(fixedTrie(rows),0,all);counts.push([even,rows.length,other.length,nodes,words]);
  }
  boards.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  if(new Set(boards).size!==boards.length)throw Error('duplicate folded word');
  return {physicalClauses:1305,foldedClauses:clauses.length,counts,boards};
}
module.exports={foldedTwenty};
