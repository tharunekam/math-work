import {replayFast} from '../packed-images/reader.mjs';
export function checkDegreeLabels(bytes,count,encoding){
 const statement={boards:0,rows:0,degreeCounts:0,verifiedCandidates:0,packedAdds:0,literalBitChecks:0,legacyDegreeCalculations:0};
 const units=Array.from({length:21},(_,i)=>1n<<BigInt(22*i)).reduce((a,b)=>a|b,0n);
 function auditLabels(g,pivot){
  const width=g.length, bits=g.reduce((x,row,i)=>x|(BigInt(row)<<BigInt(22*i)),0n);
  let result=0n;for(let j=0;j<width;j++)result+=(bits>>BigInt(j))&units;
  const current=g.map((r,i)=>Number((result>>BigInt(22*i))&4194303n));
  for(let i=0;i<width;i++){let counted=0;for(let j=0;j<width;j++)if(g[i]&(1<<j))counted++;if(current[i]!==counted)throw Error('lane carry or incorrect row');}
  const rawDegree=v=>{statement.legacyDegreeCalculations++;let row=g[v],num=0;while(row){row&=row-1;num++;}return num;};
  for(const minimal of [false,true]){
    let high=0;for(let i=0;i<width;i++)if(i<2||(minimal&&current[i]>=4))high|=1<<i;
    const actual=[],old=[];for(let i=0;i<width;i++){
      if(i<2||i===pivot||(g[pivot]&(1<<i)))continue;
      if(!((i<2&&current[i]>=2)||(current[i]>=3&&(g[i]&high))))actual.push(i);
      let sat=(i<2&&rawDegree(i)>=2)||(rawDegree(i)>=3&&g.some((_,j)=>(g[i]&(1<<j))&&(j<2||(minimal&&rawDegree(j)>=4))));
      if(!sat)old.push(i);
    }
    if(actual.length!==old.length||actual.some((v,i)=>v!==old[i]))throw Error('ordered named labels');
    statement.verifiedCandidates+=width;
  }
  statement.boards++;statement.rows+=width;statement.degreeCounts+=width;statement.packedAdds+=width;
  statement.literalBitChecks+=width*width;
 }
 replayFast(bytes,count,encoding,{board:auditLabels});
 return statement;
}
