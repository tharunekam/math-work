export function retargetFirstBoard(original,firstBoards,owner) {
 const first=new Set(firstBoards[owner].tiles.map(t=>t[0])),goal=new Set(Array.from({length:100},(_,i)=>i+1).filter(k=>!first.has(k)));
 const oldSet=new Set(original.map(t=>t[0])),removed=original.map((t,i)=>[i,t[0]]).filter(([,k])=>!goal.has(k)),added=[...goal].filter(k=>!oldSet.has(k)).sort((a,b)=>a-b),rows=[];
 function perm(prefix,unused){
  if(unused.length){for(let i=0;i<unused.length;i++)perm([...prefix,unused[i]],unused.filter((_,j)=>i!==j));return;}
  const p=original.map(t=>t.slice());
  for(let j=0;j<removed.length;j++){const [i,k]=removed[j],[,x,y,w,h]=p[i],next=prefix[j],turned=w>h;
    const nw=next+(turned?1:0),nh=next+(turned?0:1);
    p[i]=[next,x+Math.round((w-nw)/2),y+Math.round((h-nh)/2),nw,nh];
  }
  rows.push({owner,replaced:removed.map((r,i)=>[r[1],prefix[i]]),tiles:p});
 }
 perm([],added);return rows;
}