const {system}=require('./restoration.cjs');
'use strict';
function colourModel(z,e,lo,hi,target,limit=1000000){
  const g=z.g,q=g.points.length,wt=[0,1,1,2],tables=Array.from({length:16},(_,m)=>Array.from({length:4},(_,i)=>i).filter(i=>m>>i&1)),support=new Int16Array(256),all=Array.from({length:78},(_,i)=>i);
  for(let x=1;x<16;x++)for(let y=1;y<16;y++)for(let a=0;a<4;a++)if(tables[x].some(i=>tables[y].some(j=>!(i&j&a))))support[16*x+y]|=1<<a;
  const range=Array.from({length:3},(_,k)=>tables.map(states=>{const v=states.map(u=>k===0?wt[u]:u>>(k-1)&1);return [Math.min(...v),Math.max(...v)];}));
  const start=Uint8Array.from(lo,(l,k)=>[0,1,2,3].reduce((s,v)=>s+((wt[v]>=l&&wt[v]<=hi[k]?1:0)<<v),0)),rootEx=175-q;
  for(let i=0;i<78;i++)if(start[i]===6){start[i]=2;break;}
  let nodes=0,answer=null,cut=false;
  function solve(domain){
    if(++nodes>limit){cut=true;return true;}let update=true;
    function sumCut(list,k,L,H){let mn=0,mx=0;for(const i of list){const r=range[k][domain[i]];mn+=r[0];mx+=r[1];}if(mn>H||mx<L)return false;for(const i of list){const r=range[k][domain[i]];let allowed=0;for(const v of tables[domain[i]]){const w=k===0?wt[v]:v>>(k-1)&1;if(w+mn-r[0]<=H&&w+mx-r[1]>=L)allowed|=1<<v;}if(!allowed)return false;if(allowed!==domain[i]){domain[i]=allowed;update=true;}}return true;}
    while(update){update=false;for(let v=0;v<13;v++)if(!sumCut(z.inc[v],0,target[v],target[v]))return false;
      for(let k=1;k<=2;k++)if(!sumCut(all,k,43,43+rootEx))return false;
      for(const[a,b,c]of g.faces){for(const [i,j,k]of[[a,b,c],[b,c,a],[c,a,b]]){const v=domain[i]&support[16*domain[j]+domain[k]];if(!v)return false;if(v!==domain[i]){domain[i]=v;update=true;}}}
    }
    let best=-1,dom=5;for(let i=0;i<78;i++){const n=tables[domain[i]].length;if(n>1&&n<dom){best=i;dom=n;}}
    if(best<0){answer=Array.from(domain,i=>tables[i][0]);return true;}for(const v of tables[domain[best]]){const d=domain.slice();d[best]=1<<v;if(solve(d))return true;}return false;
  }
  solve(start);return{nodes,cut,answer};
}
function physicalResult(z,outsiders,states){const g=z.g,bits=s=>{let at=0;for(const cl of states)if(cl&s)at++;return at;};
 const word=[];for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++){let v;
   if(j===13&&k===14)v=!outsiders.includes(i);else if(k>=13)v=states[g.index[1<<i|1<<j]]>>(k-13)&1;else v=g.bits[1<<i|1<<j|1<<k];word.push(Number(v));
 }
 const result=system(15,word.join(''));if(result.points.length!==272||result.codeg[13][14]!==11||Math.min(...result.degree)<54)throw Error('candidate edge/degree mismatch');
 for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++)for(let d=c+1;d<15;d++){const m=(1<<a)|(1<<b)|(1<<c)|(1<<d);if([a,b,c,d].every(v=>result.bits[m^(1<<v)]))throw Error('tetrahedron');}
 return{old:g.points.length,outsiders,degrees:Array.from(result.degree),word:word.join('')};}
module.exports={colourModel,physicalResult};
