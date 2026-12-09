'use strict';
const {contactPairs} = require('./primary-cap-contact-pairs.cjs');

function run() {
  const points = [];
  for (let x=0; x<5; x++) for (let y=0; y<5; y++) points.push([x,y]);
  const distance = points.map(([x,y]) => points.map(([a,b]) => (x-a)**2+(y-b)**2));
  const cache = new Map();
  let boards=0, eligible=0, outsiders=0, doubleContacts=0, commonMateContacts=0;
  function inspect(board) {
    boards++;
    let diameter=0, second=0;
    for (let a=0; a<board.length; a++) for (let b=a+1; b<board.length; b++) {
      const value=distance[board[a]][board[b]];
      if (value>diameter) {second=diameter;diameter=value;}
      else if (value<diameter && value>second) second=value;
    }
    if (!second || diameter>2*second) return;
    const endpoints = new Set();
    for (const a of board) for (const b of board) {
      if (distance[a][b]===diameter) {endpoints.add(a);endpoints.add(b);}
    }
    const n=endpoints.size;
    if (n<3) return;
    const old=[...endpoints], rest=board.filter(vertex => !endpoints.has(vertex));
    if (!rest.length) return;
    const sum=old.reduce((r,j)=>[r[0]+points[j][0],r[1]+points[j][1]],[0,0]);
    const centered = j => [n*points[j][0]-sum[0],n*points[j][1]-sum[1]];
    old.sort((a,b)=>{
      const [x,y]=centered(a),[u,v]=centered(b);
      const halfA=+(y>0||(y===0&&x>0)),halfB=+(v>0||(v===0&&u>0));
      return halfB-halfA || -(x*v-y*u);
    });
    const edges=[];
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++) {
      if(distance[old[a]][old[b]]===diameter)edges.push([a,b]);
    }
    const key=n+':'+JSON.stringify(edges);
    let result=cache.get(key);
    if(!result){result=contactPairs(n,edges);cache.set(key,result);}
    const allowed=new Map(result.allowed.map(({pair,common})=>[pair.join(','),common]));
    const seen=new Set();
    let cross=0,internal=0;
    for(let a=0;a<rest.length;a++)for(let b=a+1;b<rest.length;b++) {
      if(distance[rest[a]][rest[b]]===second)internal++;
    }
    for(const u of rest){
      const contacts=[];
      for(let a=0;a<n;a++)if(distance[u][old[a]]===second)contacts.push(a);
      if(contacts.length>2)throw Error('three primary contacts');
      cross+=contacts.length;outsiders++;
      if(contacts.length!==2)continue;
      doubleContacts++;
      const mask=contacts.join(',');
      if(!allowed.has(mask))throw Error('physical two-contact pair excluded');
      if(seen.has(mask))throw Error('duplicate two-contact pair');
      seen.add(mask);
      if(allowed.get(mask)){
        commonMateContacts++;
        if(rest.some(v=>v!==u&&distance[u][v]===second))throw Error('common-mate contact not isolated');
      }
    }
    const maximum=2*rest.length+Math.floor(Math.min(rest.length,result.noncommon)/2);
    if(cross+internal>maximum)throw Error('outside frequency bound violated');
    eligible++;
  }
  function visit(board,start,size){
    if(board.length===size){inspect(board);return;}
    for(let vertex=start;vertex<=points.length-size+board.length;vertex++){
      board.push(vertex);visit(board,vertex+1,size);board.pop();
    }
  }
  for(let size=4;size<=8;size++)visit([],0,size);
  if(boards!==1805155)throw Error('incomplete integer-grid universe');
  return {boards,eligible,outsiders,doubleContacts,commonMateContacts,diameterGraphs:cache.size,passed:true};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
