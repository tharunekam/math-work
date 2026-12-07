function exchangeNeighbours(words){
 const pos=new Map(),ap=Array.from({length:90},()=>[]);
 for(let i=0;i<90;i++)pos.set(1n<<BigInt(i),i);
 for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
   const z=Array.from({length:4},(_,j)=>1n<<BigInt(a+j*d)),m=z.reduce((x,y)=>x|y,0n);
   for(const p of z)ap[pos.get(p)].push(m^p);
 }
 const mask=(1n<<45n)-1n,full=(1n<<90n)-1n,seen=new Set();
 let moves=0;const rev=w=>BigInt('0b'+w.toString(2).padStart(90,'0').split('').reverse().join(''));
 for(const decimal of words){
   const w=BigInt(decimal);
   for(let v=(full^w)&(full^mask);v;v&=v-1n){
     const bit=v&-v;let choices=w&mask;
     for(const tr of ap[pos.get(bit)])if((w&tr)===tr){choices&=tr;if(!choices)break;}
     for(let z=choices;z;z&=z-1n){
       const next=(w^(z&-z))|bit;
       for(let d=1n;3n*d<90n;d++)if(next&(next>>d)&(next>>(2n*d))&(next>>(3n*d)))throw Error('physical');
       seen.add(next.toString());seen.add(rev(next).toString());moves+=2;
     }
   }
 }
 return {moves,boards:[...seen].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};
}

function exchangeClosure(words){
 const pos=new Map(),ap=Array.from({length:90},()=>[]);
 for(let i=0;i<90;i++)pos.set(1n<<BigInt(i),i);
 for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
   const z=Array.from({length:4},(_,j)=>1n<<BigInt(a+j*d)),m=z.reduce((x,y)=>x|y,0n);
   for(const p of z)ap[pos.get(p)].push(m^p);
 }
 const mask=(1n<<45n)-1n,full=(1n<<90n)-1n,seen=new Set();
 let moves=0;const queue=[...new Set(words)];for(const w of queue)seen.add(w);
 for(let index=0;index<queue.length;index++){
   if(queue.length>200000)throw Error("closure budget"); const decimal=queue[index];
   const w=BigInt(decimal);
   for(let v=full^w;v;v&=v-1n){
     const bit=v&-v;let choices=w;
     for(const tr of ap[pos.get(bit)])if((w&tr)===tr){choices&=tr;if(!choices)break;}
     for(let z=choices;z;z&=z-1n){
       const next=(w^(z&-z))|bit;
       for(let d=1n;3n*d<90n;d++)if(next&(next>>d)&(next>>(2n*d))&(next>>(3n*d)))throw Error('physical');
       moves++;const s=next.toString();if(!seen.has(s)){seen.add(s);queue.push(s);}
     }
   }
 }
 return {moves,boards:[...seen].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};
}

function initialSeeds(left21,larger,earlier87,fixed){
  const reverse=w=>BigInt('0b'+w.toString(2).padStart(90,'0').split('').reverse().join(''));
  const shapes=new Set(earlier87);
  for(const s of [...left21,...larger]){
    const b=BigInt(s);
    for(const x of [b,reverse(b)])shapes.add(BigInt('0b'+x.toString(2).replace(/0+$/,'')).toString());
  }
  const seeds=new Set([fixed]);
  for(const s of shapes){
    const word=BigInt(s),width=word.toString(2).length;
    for(let i=0;i<=90-width;i++)seeds.add((word<<BigInt(i)).toString());
  }
  return [...seeds];
}
module.exports={exchangeNeighbours,exchangeClosure,initialSeeds};

if(require.main===module){
  const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
  const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
  const left=read('equality-21.json').boards,other=read('equality-22-through-24.json').sides.flatMap(x=>x.boards);
  const fixed=read('reflection-fixed.json').boards[0];
  const seeds=initialSeeds(left,other,['129748919153371776719903287','142869426419483925776917867'],fixed);
  const cross=exchangeNeighbours(left),closed=exchangeClosure(seeds);
  const mask=(1n<<45n)-1n,balanced=closed.boards.filter(w=>(BigInt(w)&mask).toString(2).replace(/0/g,'').length===20);
  const report={initialLabelled:seeds.length,closedLabelled:closed.boards.length,balancedLabelled:balanced.length,
    directedMoves:closed.moves,crossMoves:cross.moves,crossNeighbours:cross.boards,balanced};
  assert.deepEqual(report,read('exchange-balanced.json'));
  console.log(JSON.stringify({initial:seeds.length,closed:closed.boards.length,balanced:balanced.length,directedMoves:closed.moves}));
}
