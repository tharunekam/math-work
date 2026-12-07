const {system}=require('./restoration.cjs');
'use strict';
function colourModel(z,e,lo,hi,target,limit=1000000){
  const g=z.g,q=g.points.length,wt=[0,1,1,2],tables=Array.from({length:16},(_,m)=>Array.from({length:4},(_,i)=>i).filter(i=>m>>i&1)),support=new Int16Array(256),all=Array.from({length:78},(_,i)=>i);
  for(let x=1;x<16;x++)for(let y=1;y<16;y++)for(let a=0;a<4;a++)if(tables[x].some(i=>tables[y].some(j=>!(i&j&a))))support[16*x+y]|=1<<a;
  const range=Array.from({length:3},(_,k)=>tables.map(states=>{const v=states.map(u=>k===0?wt[u]:u>>(k-1)&1);return [Math.min(...v),Math.max(...v)];}));
  const start=Uint8Array.from(lo,(l,k)=>[0,1,2,3].reduce((s,v)=>s+((wt[v]>=l&&wt[v]<=hi[k]?1:0)<<v),0)),rootEx=175-q;
  for(let i=0;i<78;i++)if(start[i]===6){start[i]=2;break;}
  let nodes=0,answer=null,cut=false;const answers=[];
  function solve(domain){
    if(++nodes>limit){cut=true;return true;}let update=true;
    function sumCut(list,k,L,H){let mn=0,mx=0;for(const i of list){const r=range[k][domain[i]];mn+=r[0];mx+=r[1];}if(mn>H||mx<L)return false;for(const i of list){const r=range[k][domain[i]];let allowed=0;for(const v of tables[domain[i]]){const w=k===0?wt[v]:v>>(k-1)&1;if(w+mn-r[0]<=H&&w+mx-r[1]>=L)allowed|=1<<v;}if(!allowed)return false;if(allowed!==domain[i]){domain[i]=allowed;update=true;}}return true;}
    while(update){update=false;for(let v=0;v<13;v++)if(!sumCut(z.inc[v],0,target[v],target[v]))return false;
      for(let k=1;k<=2;k++)if(!sumCut(all,k,43,43+rootEx))return false;
      for(const[a,b,c]of g.faces){for(const [i,j,k]of[[a,b,c],[b,c,a],[c,a,b]]){const v=domain[i]&support[16*domain[j]+domain[k]];if(!v)return false;if(v!==domain[i]){domain[i]=v;update=true;}}}

// Exact parity consequences of two positive link colours around a doubled pair.
      const parent=new Int8Array(78),delta=new Int8Array(78);for(let t=0;t<78;t++)parent[t]=t;
      function where(i){let p=0;while(parent[i]!==i){p^=delta[i];i=parent[i];}return 2*i+p;}
      for(const [a,b,c] of g.faces)for(const [x,y,z] of [[a,b,c],[b,c,a],[c,a,b]])if(domain[x]===8&&!(domain[y]&9)&&!(domain[z]&9)){
        const v=where(y),w=where(z);if(v>>1===w>>1){if((v&1)===(w&1))return false;}else{parent[v>>1]=w>>1;delta[v>>1]=1^(v&1)^(w&1);}
      }
      const pinned=new Int8Array(78).fill(-1);
      for(let t=0;t<78;t++)if(domain[t]===2||domain[t]===4){const at=where(t),p=(at&1)^Number(domain[t]===4),r=at>>1;if(pinned[r]>=0&&p!==pinned[r])return false;pinned[r]=p;}
      for(let t=0;t<78;t++)if(domain[t]===6){const at=where(t),p=pinned[at>>1];if(p>=0){domain[t]=1<<(1+((at&1)^p));update=true;}}
      for(const [a,b,c] of g.faces)if(!(domain[a]&9)&&!(domain[b]&9)&&!(domain[c]&9)){
        const x=where(a),y=where(b),z=where(c);if(x===y&&y===z)return false;
        for(const[u,v,t]of[[x,y,c],[y,z,a],[z,x,b]])if(u===v){const w=where(t);if(w>>1===u>>1){if((u&1)===(w&1))return false;}else{const p=pinned[u>>1];if(p>=0&&domain[t]===6){domain[t]=1<<(1+(p^(u&1)^1));update=true;}}}
      }
    }
    let best=-1,priority=-1,groups=[];for(let i=0;i<78;i++){const m=domain[i];if((m&(m-1))===0)continue;const distinct=[m&1,m&6,m&8].filter(Boolean),score=(distinct.length===1?0:1000)+(distinct.length===2?30:0)+g.codeg[g.pairs[i][0]][g.pairs[i][1]];if(score>priority){priority=score;best=i;groups=distinct.length===1?[2,4]:distinct;}}
    if(best<0){answer=Array.from(domain,i=>tables[i][0]);answers.push(answer);return false;}for(const s of groups){const d=domain.slice();d[best]=s;if(solve(d))return true;}return false;
  }
  solve(start);return{nodes,cut,answers};
}
function physicalResult(z,outsiders,states){const g=z.g,bits=s=>{let at=0;for(const cl of states)if(cl&s)at++;return at;};
 const word=[];for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++){let v;
   if(j===13&&k===14)v=!outsiders.includes(i);else if(k>=13)v=states[g.index[1<<i|1<<j]]>>(k-13)&1;else v=g.bits[1<<i|1<<j|1<<k];word.push(Number(v));
 }
 const result=system(15,word.join(''));if(result.points.length!==272||result.codeg[13][14]!==11||Math.min(...result.degree)<54)throw Error('candidate edge/degree mismatch');
 for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++)for(let d=c+1;d<15;d++){const m=(1<<a)|(1<<b)|(1<<c)|(1<<d);if([a,b,c,d].every(v=>result.bits[m^(1<<v)]))throw Error('tetrahedron');}
 return{old:g.points.length,outsiders,degrees:Array.from(result.degree),word:word.join('')};}
module.exports={colourModel,physicalResult};
