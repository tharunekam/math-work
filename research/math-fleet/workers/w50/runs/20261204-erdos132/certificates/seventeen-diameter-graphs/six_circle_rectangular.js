'use strict';
// In a one-rare set of order >=17 and eight distances, the only candidate
// six-circle host is two rotated copies of three consecutive powers of u.
// Seven distinct positive chord squares correspond to seven distinct edge classes.
function sixCircleRectangularTest(m){
 const pins=[[0,0],[1,0],[2,0],[0,1],[1,1],[2,1]],classes=new Map(),base=pins.map(()=>Array(6).fill(-1));
 for(let i=0;i<6;i++)for(let j=0;j<i;j++){let x=pins[i][0]-pins[j][0],y=pins[i][1]-pins[j][1];if(y<0||(!y&&x<0)){x=-x;y=-y;}const k=x+','+y;if(!classes.has(k))classes.set(k,classes.size);base[i][j]=base[j][i]=classes.get(k);}
 if(classes.size!==7)throw Error('unexpected chord count');
 const patterns=new Map();
 function permute(p,rest){if(rest.length){for(const k of rest)permute([...p,k],rest.filter(j=>j!==k));return;}
  const groups=[],ids=new Map();for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){const k=base[p[i]][p[j]];if(!ids.has(k))ids.set(k,ids.size);groups.push(ids.get(k));}patterns.set(groups.join(''),groups);
 }permute([],[0,1,2,3,4,5]);
 const edges=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)edges.push((1<<i)|(1<<j));
 const layouts=new Map(),decisions=new Map(),pop=v=>{let n=0;for(;v;v&=v-1)n++;return n;};
 function fits(dom){const key=dom.join(',');if(decisions.has(key))return decisions.get(key);
  function inject(groups){const order=groups.slice().sort((a,b)=>pop(a)-pop(b));function go(i,used){if(i===order.length)return true;let free=order[i]&~used;while(free){const t=free&-free;if(go(i+1,used|t))return true;free^=t;}return false;}return go(0,0);}
  for(const pattern of patterns.values()){const groups=Array(7).fill(255);let ok=true;for(let i=0;i<15;i++)if(!(groups[pattern[i]]&=dom[i])){ok=false;break;}if(ok&&inject(groups)){decisions.set(key,true);return true;}}decisions.set(key,false);return false;}
 function test(domains,circles){for(const mask of circles||[]){if(pop(mask)!==6)continue;if(!layouts.has(mask))layouts.set(mask,edges.flatMap((e,i)=>(e&mask)===e?[i]:[]));if(!fits(layouts.get(mask).map(i=>domains[i])))return 'six-circle-rectangular-pattern';}return null;}
 return {test,patterns:patterns.size};
}
module.exports={sixCircleRectangularTest};
