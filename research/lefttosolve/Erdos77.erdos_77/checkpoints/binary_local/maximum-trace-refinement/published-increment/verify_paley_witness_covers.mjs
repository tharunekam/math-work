export function verifyWitnessCovers() {
  const O=[2,4,5,6,9,10,11,12,13,14,15,16];
  const witnesses=[[0,1,true,[2,9,16]],[0,3,false,[6,10,14]],[1,3,true,[2,5,16]],[0,7,false,[10,12,14]],[1,7,false,[4,12,13]],[3,7,true,[5,11,16]],[0,8,true,[4,9,16]],[1,8,false,[11,13,15]],[3,8,false,[13,14,15]],[7,8,true,[6,9,16]]];
  const base=[0,1,3,7,8];
  const q=new Set([1,2,4,8,9,13,15,16]),red=(x,y)=>q.has((x+17-y)%17);
  const vertex2=[1,1,1,1,1,1,1,1,0,0,1,0];
  const witness2=[0,1,2,1,1,0,1,2,0,1];
  for(const [a,b,color,actual] of witnesses) {
    if(!base.includes(a)||!base.includes(b)||red(a,b)!==color)throw Error('wrong old edge');
    const expected=O.filter(x=>red(x,a)===color&&red(x,b)===color);
    if(expected.join()!=actual.join())throw Error('incorrect witness neighborhood');
  }
  const rows=witnesses.map(w=>w[3]);
  if(new Set(witnesses.map(w=>[w[0],w[1]].sort((a,b)=>a-b).join())).size!==10)throw Error('missing edge');
  const val=O.map(v=>rows.reduce((z,W,j)=>z+(W.includes(v)?witness2[j]:0),0));
  const use=rows.map(W=>O.reduce((z,v,i)=>z+(W.includes(v)?vertex2[i]:0),0));
  const sum=a=>a.reduce((u,v)=>u+v,0);
  if(Math.min(...val)<2||Math.max(...use)>2||sum(vertex2)!==9||sum(witness2)!==9)throw Error('LP');
  const hist={};for(let mask=0;mask<1024;mask++){const s=new Set;let count=0;
    rows.forEach((W,i)=>{if((mask>>i)&1){count++;W.forEach(v=>s.add(v));}});
    if(s.size===O.length)hist[count]=(hist[count]??0)+1;}
  if(Math.min(...Object.keys(hist).map(Number))!==5||hist[5]!==8)throw Error('integer cover');
  return {base,outside:O,witnesses,doubledPrimal:witness2,doubledDual:vertex2,
    doubledCoverage:val,doubledEdgeUse:use,twiceFractionalOptimum:9,integerCoversBySize:hist};
}

process.stdout.write(JSON.stringify(verifyWitnessCovers(),null,2)+"\n");
