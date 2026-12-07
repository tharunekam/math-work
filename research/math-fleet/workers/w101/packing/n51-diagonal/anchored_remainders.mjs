export function anchoredRemainders(n,boards,maxRemainderCount=26,nodeLimit=20000000) {
  if (n>51) throw Error("51-label allocation limit");
  const target=2**n-1, targetArea=n*(n+1)*(n+2)/3;
  const area=Array.from({length:4},()=>new Uint32Array(65536));
  const count=new Uint8Array(65536);
  for(let j=1;j<65536;j++){
    const least=j&-j,bit=31-Math.clz32(least);
    count[j]=count[j^least]+1;
    for(let l=0;l<4;l++){const k=16*l+bit+1;area[l][j]=area[l][j^least]+k*(k+1);}
  }
  const leaves=[];
  for (const h of new Set(boards)) {
    const m=Number.parseInt(h,16);
    if(!Number.isSafeInteger(m)||m>target)continue;
    const lo=m>>>0,hi=Math.floor(m/4294967296);
    const limbs=[lo&65535,lo>>>16,hi&65535,hi>>>16];
    leaves.push({m,hex:h,lo,hi,count:limbs.reduce((z,x)=>z+count[x],0),
      area:limbs.reduce((z,x,i)=>z+area[i][x],0)});
  }
  leaves.sort((a,b)=>a.area-b.area||a.m-b.m);
  const path=[],found=new Map(),byDepth=[],solutions=[];
  let visited=0,capped=false;
  function visit(left,low,high,units,cell,options) {
    if(++visited>nodeLimit){capped=true;return;}
    const depth=path.length;
    byDepth[depth]=(byDepth[depth]??0)+1;
    if(!left){solutions.push([...path]);return;}
    const side=Math.sqrt(cell);
    if(depth && units>=7 && units<=maxRemainderCount && Number.isInteger(side) &&
        side%2===0 && (high ? 64-Math.clz32(high) : 32-Math.clz32(low))<side && !found.has(left)) {
      found.set(left,{n,known:[...path],side,need:left.toString(16),count:units});
    }
    for(let i=0;i<options.length;i++){
      const a=options[i], nextCells=cell-a.area;
      if(nextCells>0 && (nextCells<256 || units-a.count<7))continue;
      const next=[];
      for(let j=i+1;j<options.length;j++){
        const b=options[j]; if((a.lo&b.lo)||(a.hi&b.hi))continue;
        next.push(b);
      }
      path.push(a.hex);visit(left-a.m,low^a.lo,high^a.hi,units-a.count,nextCells,next);path.pop();
      if(capped)return;
    }
  }
  visit(target,target>>>0,Math.floor(target/4294967296),n,targetArea,leaves);
  return {n,candidates:leaves.length,visited,capped,byDepth,solutions,remainder:[...found.values()]};
}
