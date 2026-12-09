'use strict';
function tables(hex,palette=8){
 if(palette!==8||hex.trim().length!==65536)throw Error('eight-rank input expected');hex=hex.trim();
 const ordinary=Array.from({length:6},()=>new Uint8Array(32768)),circular=Array.from({length:6},()=>new Uint8Array(32768));
 let possible=0,rim=0;
 for(let i=0;i<262144;i++){if(!(parseInt(hex[i>>2],16)&1<<(i%4)))continue;const rank=Array.from({length:6},(_,k)=>((i>>(3*k))&7)+1);
  // Ptolemy: diagonal product <= sum of opposite edge products. Expand in positive length gaps.
  let pos=false,neg=false;for(let a=0;a<8;a++)for(let b=a;b<8;b++){
   const term=(x,y)=>Number(a<rank[x]&&b<rank[y])+Number(a!==b&&b<rank[x]&&a<rank[y]);
   const v=term(1,4)-term(0,5)-term(2,3);if(v>0)pos=true;if(v<0)neg=true;
  }
  if(pos&&!neg)continue;possible++;const circle=pos===neg;if(circle)rim++;
  for(let k=0;k<6;k++){const shift=3*k,low=(1<<shift)-1,j=(i&low)|((i>>(shift+3))<<shift),v=1<<(rank[k]-1);
   ordinary[k][j]|=v;if(circle)circular[k][j]|=v;}
 }
 return {ordinary,circular,possible,rim};
}
const bitCount=Array.from({length:256},(_,n)=>{let s=0;for(;n;n&=n-1)s++;return s;});
function makeArcGrade(n,tab,budget=4096){
 const Q=[],id=Array.from({length:n},()=>[]);let p=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=p++;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)
  Q.push({edges:[id[a][b],id[a][c],id[a][d],id[b][c],id[b][d],id[c][d]],mask:1<<a|1<<b|1<<c|1<<d});
 const normal=new Map(),cyclic=new Map();
 function supports(v,circle){
  let key=0;for(const x of v)key=256*key+x;const memo=circle?cyclic:normal;if(memo.has(key))return memo.get(key);
  const order=[0,1,2,3,4,5].sort((i,j)=>bitCount[v[i]]-bitCount[v[j]]),last=order.pop();
  let cost=1;for(const h of order)cost*=bitCount[v[h]];if(cost>budget)return v;
  const table=(circle?tab.circular:tab.ordinary)[last],out=[0,0,0,0,0,0],chosen=[0,0,0,0,0,0];
  function visit(depth,idx){if(depth===5){const allowed=table[idx]&v[last];if(allowed){
     out[last]|=allowed;for(const j of order)out[j]|=chosen[j];return out.every((a,i)=>a===v[i]);
    }return false;}
   const j=order[depth],shift=3*(j<last?j:j-1);for(let m=v[j];m;m&=m-1){const b=m&-m;chosen[j]=b;
    if(visit(depth+1,idx|((31-Math.clz32(b))<<shift)))return true;}return false;
  }visit(0,0);if(memo.size<500000)memo.set(key,out);return out;
 }
 return (d,circles=[])=>{let changed=false;
  for(const {edges,mask} of Q){const v=edges.map(i=>d[i]),c=circles.some(s=>(mask&s)===mask),s=supports(v,c);
   if(!s[0])return {ok:false,rule:c?'cyclic-absolute-quartet':'absolute-quartet'};
   for(let k=0;k<6;k++)if(s[k]!==v[k]){d[edges[k]]=s[k];changed=true;}}
  return {ok:true,changed};};
}
module.exports={tables,makeArcGrade};
