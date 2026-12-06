"use strict";
function classificationAudit(){
  const pc=m=>{let c=0;while(m){m&=m-1;c++}return c};
  const res={fans:0,optimalSizeMasks:0,accepted:0,noEndpoint:0,oneEndpoint:0,bothEndpointsRetainedEdge:0,bothEndpointsSplitSlots:0,passed:false};
  for(let r=1;r<=4;r++)for(let code=0;code<3**(r*(r-1)/2);code++){
    const n=3*r+2,full=(1<<n)-1,edges=[],arc=Array.from({length:r},()=>Array(r).fill(false));let d=code;
    const t=i=>2+3*i,x=i=>3+3*i,y=i=>4+3*i;
    edges.push([0,1]);
    for(let i=0;i<r;i++)edges.push([0,x(i)],[1,y(i)],[t(i),x(i)],[t(i),y(i)]);
    for(let i=0;i<r;i++)for(let j=i+1;j<r;j++){let a=d%3;d=Math.floor(d/3);if(a!==1){edges.push([x(i),y(j)]);arc[i][j]=true}if(a!==0){edges.push([x(j),y(i)]);arc[j][i]=true}}
    const eMasks=edges.map(([i,j])=>(1<<i)|(1<<j));
    const witnesses=Array.from({length:r+2},()=>[]);
    for(let m=0;m<=full;m++){let k=pc(m);if(k<=r+1&&eMasks.every(e=>(m&e)!==e))witnesses[k].push(m)}
    res.fans++;
    for(let z=0;z<=full;z++){
      let count=pc(z);if(count===0||count%3)continue;let g=count/3;if(g>r)continue;
      let cap=r+1-g,valid=!witnesses[cap+1].some(m=>(m&z)===0);
      let E=z&3,whole=[],intact=[],partials=[];
      for(let i=0;i<r;i++){let k=(z>>t(i))&7;if(k===7)whole.push(i);else if(k===0)intact.push(i);else partials.push([i,k])}
      let type=null;
      if(E===0&&whole.length===g&&!partials.length)type="noEndpoint";
      if((E===1||E===2)&&whole.length===g-1&&partials.length===1){
        let [i,k]=partials[0];
        if(E===1&&k===3&&intact.every(j=>arc[j][i])||E===2&&k===5&&intact.every(j=>arc[i][j]))type="oneEndpoint";
      }
      if(E===3){
        if(g===r&&whole.length===g-1&&partials.length===1&&(partials[0][1]===2||partials[0][1]===4))type="bothEndpointsRetainedEdge";
        if(whole.length===g-2&&partials.length===2){
          let a=partials.find(p=>p[1]===5),b=partials.find(p=>p[1]===3);
          if(a&&b&&arc[a[0]][b[0]]&&intact.every(k=>arc[a[0]][k]&&arc[k][b[0]]))type="bothEndpointsSplitSlots";
        }
      }
      if(valid!==!!type)throw Error(JSON.stringify({r,code,z,g,type,valid}));
      res.optimalSizeMasks++;
      if(valid){res.accepted++;res[type]++}
    }
  }
  res.passed=true;return res
}
console.log(JSON.stringify(classificationAudit(),null,2));
