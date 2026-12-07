"use strict";
const {generateForest}=require("./sharp-full-depth.cjs");
function fromZeroRoot(universe, root, cap) {
  const nodes=new Map(),origins=[];
  function birth(p){origins.push(p);return 2**(origins.length-1);}
  for(const p of root.X)nodes.set(p,{mask:birth(p),size:0,parents:[]});
  const options=new Map();
  for(const [p,k,j,parents] of universe) {
    if(p<=root.b||j!==0)continue;
    if(p>cap)break;
    let mask=0,size=1,valid=true;
    for(const q of parents){const n=nodes.get(q);if(!n||(mask&n.mask)){valid=false;break;}mask|=n.mask;size+=n.size;}
    if(!valid)continue;
    if(!parents.length)mask=birth(p);
    const n={p,k,parents,mask,size};
    nodes.set(p,n);
    const prev=options.get(mask);
    if(!prev||size>prev.size)options.set(mask,{size,list:[p]});
    else if(size===prev.size)prev.list.push(p);
  }
  const table=new Map([[0,{size:0,count:1n,ends:[]}]]);
  for(const [mask,opt] of options) {
    for(const [m,prev] of [...table]) {
      if((m&mask)!==0)continue;
      const dest=m|mask,size=prev.size+opt.size,count=prev.count*BigInt(opt.list.length),saved=table.get(dest);
      if(!saved||size>saved.size)table.set(dest,{size,count,ends:[...prev.ends,opt.list[0]]});
      else if(size===saved.size)table.set(dest,{...saved,count:saved.count+count});
    }
  }
  let best=0,count=0n,example=[];
  for(const row of table.values()){
    if(row.size>best){best=row.size;count=row.count;example=row.ends;}
    else if(row.size===best)count+=row.count;
  }
  const seen=new Set();
  function add(p){if(root.X.includes(p))return;if(seen.has(p))throw Error("Repeated label");seen.add(p);nodes.get(p).parents.forEach(add);}
  example.forEach(add);
  const word=[...seen].sort((a,b)=>a-b);
  if(word.length!==best)throw Error("Witness length mismatch");
  const support=new Set(root.X);
  let D=2n**BigInt(root.exponent),firstTerminal=null;
  for(const p of word){const r=nodes.get(p);if(r.parents.some(q=>!support.delete(q)))throw Error("Required factor unavailable");
    if(2n**BigInt(r.k)*r.parents.reduce((a,q)=>a*BigInt(q),1n)!==BigInt(p+1))throw Error("Recipe mismatch");
    D*=2n**BigInt(r.k);support.add(p);
    if(D>=6n*[...support].reduce((a,q)=>a*BigInt(q),1n)&&firstTerminal===null)firstTerminal=p;
  }
  return {root,ceiling:cap,reachable:nodes.size-root.X.length,origins,maximum:best,maximizers:String(count),
    ends:example,word,exampleFirstTerminal:firstTerminal};
}
const ceiling=4115825761;
const rootStates=[
  {
    "b": 383,
    "exponent": 46,
    "X": [
      13,
      43,
      47,
      61,
      127,
      151,
      383
    ]
  },
  {
    "b": 191,
    "exponent": 45,
    "X": [
      13,
      43,
      47,
      61,
      127,
      151,
      191
    ]
  },
  {
    "b": 257,
    "exponent": 40,
    "X": [
      13,
      47,
      61,
      127,
      151,
      257
    ]
  },
  {
    "b": 281,
    "exponent": 40,
    "X": [
      13,
      43,
      61,
      127,
      151,
      281
    ]
  }
];
const graph=generateForest(ceiling);
const rows=[...graph.nodes].map(([p,r])=>[p,r.k??0,r.j??0,r.parents,Number(r.mask),r.cost,r.size]);
const answers=rootStates.map(root=>fromZeroRoot(rows,root,ceiling));
process.stdout.write(JSON.stringify(answers,null,2)+"\n");
