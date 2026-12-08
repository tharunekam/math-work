"use strict";
/** Canonical Huffman codes for the four physical tree symbols. Sorting a
 * disjoint matching changes only the order in which its physical APs are
 * named. The independent board checker verifies the decoded tree again. */
function train(pairs,codec,mode="frequency") {
  const counts=new Map(),count=x=>counts.set(x,(counts.get(x)||0)+1);
  const id=(a,d)=>a+90*(d-1);
  function visit(t){
    if(t[0]===1)for(const [a,d] of t[1])count(id(a,d));
    if(t[0]===2||t[0]===3)count(id(t[1],t[2]));
    if(t[0]===2)t[3].forEach(visit);
  }
  for(const [,encoded] of pairs)visit(codec.decodeTree(encoded));
  const ids=[...counts.keys()].sort((a,b)=>mode==="frequency"?counts.get(b)-counts.get(a)||a-b:a-b);
  const ranks=new Map(ids.map((a,i)=>[a,i]));
  const hist=Array.from({length:4},()=>new Map());
  for(const [,encoded] of pairs)symbols(codec.decodeTree(encoded),ranks,(group,sym)=>hist[group].set(sym,(hist[group].get(sym)||0)+1));
  const books=hist.map(m=>{
    const queue=[...m].map(([sym,n])=>({sym,n,lo:sym}));
    const pull=()=>{queue.sort((a,b)=>a.n-b.n||a.lo-b.lo);return queue.shift();};
    while(queue.length>1){const a=pull(),b=pull();queue.push({a,b,n:a.n+b.n,lo:Math.min(a.lo,b.lo)});}
    const out=[];
    function measure(t,d){if("sym" in t)out.push([Math.max(1,d),t.sym]);else{measure(t.a,d+1);measure(t.b,d+1);}}
    measure(queue[0],0);out.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    const countByDepth=Array(out[out.length-1][0]+1).fill(0);
    for(const [depth] of out)countByDepth[depth]++;
    return {countByDepth,symbols:out.map(x=>x[1])};
  });
  return {ids,books};
}
function symbols(t,ranks,emit) {
  const ix=(a,d)=>ranks.get(a+90*(d-1));
  if(t[0]===0){emit(0,0);return;}
  if(t[0]===1){
    const list=t[1].map(([a,d])=>ix(a,d)).sort((a,b)=>a-b);
    emit(0,list.length);emit(1,list[0]);for(let i=1;i<list.length;i++)emit(2,list[i]-list[i-1]-1);
    return;
  }
  emit(0,t[0]===3?128:128+t[3].length);emit(3,ix(t[1],t[2]));
  if(t[0]===2)for(const c of t[3])symbols(c,ranks,emit);
}
const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
function bookIndex(book) {
  let code=0,n=0;const map=new Map();
  for(let depth=1;depth<book.countByDepth.length;depth++){
    code*=2;
    for(let j=0;j<book.countByDepth[depth];j++){
      map.set(book.symbols[n++],code.toString(2).padStart(depth,"0"));code++;
    }
  }
  return map;
}
function writer(model){
  const ranks=new Map(model.ids.map((a,i)=>[a,i])),maps=model.books.map(bookIndex);
  return tree=>{
    const codes=[];symbols(tree,ranks,(g,v)=>codes.push(maps[g].get(v)));
    const bits=codes.join("");let text="";
    for(let i=0;i<bits.length;i+=6)text+=alphabet[parseInt(bits.slice(i,i+6).padEnd(6,"0"),2)];
    return [bits.length,text];
  };
}
function read(model,n,text) {
  if(text.length!==Math.ceil(n/6))throw Error("wrong encoded extent");
  let cursor=0;
  function bit(){if(cursor>=n)throw Error("missing code");const c=alphabet.indexOf(text[Math.floor(cursor/6)]);
    if(c<0)throw Error("bad alphabet");return c>>(5-cursor++%6)&1;}
  function next(g){
    const b=model.books[g];let acc=0,offset=0;
    for(let i=1;i<b.countByDepth.length;i++){
      acc=acc*2+bit();const count=b.countByDepth[i];
      if(acc<count)return b.symbols[offset+acc];acc-=count;offset+=count;
    }
    throw Error("unknown canonical code");
  }
  const physical=ix=>{const v=model.ids[ix];if(!Number.isInteger(v))throw Error("unknown physical AP");return [v%90,1+Math.floor(v/90)]};
  function node(){
    const tag=next(0);
    if(!tag)return [0];
    if(tag<=45){let rank=next(1);const rows=[physical(rank)];for(let i=1;i<tag;i++){rank+=1+next(2);rows.push(physical(rank));}return [1,rows];}
    const [a,d]=physical(next(3));
    if(tag===128)return [3,a,d];
    if(tag>132)throw Error("unknown branch");
    return [2,a,d,Array.from({length:tag-128},node)];
  }
  const tree=node();if(cursor!==n)throw Error("unconsumed certificate bits");return tree;
}
module.exports={train,writer,read};
