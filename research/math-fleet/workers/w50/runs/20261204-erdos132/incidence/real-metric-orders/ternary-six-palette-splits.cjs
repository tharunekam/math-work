function sixSplits(){
 const v=Array.from({length:9},(_,i)=>i),rook=(i,j)=>Math.floor(i/3)===Math.floor(j/3)||i%3===j%3,sz=Array(9);
 const count={oneFive:0,threeThreeWithDiamond:0},richBySize={};
 function check(){
  const ids=v.filter(i=>sz[i]),c=ids.length,s=ids.reduce((n,i)=>n+sz[i],0);
  if(c>7||s+c>26)return;
  let cross=0;for(let b=0;b<c;b++)for(let a=0;a<b;a++)cross+=sz[ids[a]]*sz[ids[b]];
  if(cross<=6*s)return;
  richBySize[s]=(richBySize[s]||0)+1;
  const diamonds=ids.filter(i=>sz[i]===4);
  // Each one-color neighbor pair must contain a singleton, and a diamond cannot see even a singleton in one radius.
  if(ids.every(i=>ids.every(j=>i===j||!rook(i,j)||((sz[i]===1||sz[j]===1)&&sz[i]!==4&&sz[j]!==4))))count.oneFive++;
  if(!diamonds.length)return;
  let globalHeavy=null,ok=true;
  for(const i of diamonds){
   const banks=[ids.filter(j=>j!==i&&rook(i,j)),ids.filter(j=>j!==i&&!rook(i,j))];
   for(let b=0;b<2;b++){const ns=banks[b],mass=ns.reduce((q,j)=>q+sz[j],0);
    if(mass<5)continue;
    if(globalHeavy!==null&&globalHeavy!==b){ok=false;break}globalHeavy=b;
    if(ns.length>2){ok=false;break}
    if(ns.length===2){const [j,k]=ns;
      // Distinct nonzero F3 multiples of one difference have opposite digits.
      if((i%3+j%3+k%3)%3 || (Math.floor(i/3)+Math.floor(j/3)+Math.floor(k/3))%3){ok=false;break}
    }
   }
  }
  if(ok)count.threeThreeWithDiamond++;
 }
 function gen(i){if(i===9){check();return}for(let a=0;a<=4;a++){sz[i]=a;gen(i+1)}}gen(0);
 if(count.oneFive||count.threeThreeWithDiamond)throw Error("unexcluded ternary six-color template");
 return {richBySize,count};
}
if(typeof module!=="undefined"&&require.main===module)process.stdout.write(JSON.stringify(sixSplits(),null,2)+"\n");
