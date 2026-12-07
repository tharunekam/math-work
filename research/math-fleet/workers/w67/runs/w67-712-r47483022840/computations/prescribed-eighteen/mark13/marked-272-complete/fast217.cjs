'use strict';
const {system,twinGroups}=require('./restoration.cjs'),{localBasis,rowSearch,pop}=require('./bitset.cjs');
function fast217(id,w,target){
 const g=system(14,w),V=Array.from({length:12},(_,i)=>i+2),Q=V.map(i=>g.bits[3|1<<i]),K=localBasis(g,V),F=217-g.degree[0]-g.degree[1]+11,need=target-F,miss=24-(55-need),order=twinGroups(g,V).map(x=>x.map(i=>i-2));
 const raw=V.map((x,i)=>(Q[i]?54:55)-g.degree[x]),maps=[0,1].map(a=>V.map(x=>V.reduce((m,y,j)=>m|(g.bits[(1<<a)|(1<<x)|(1<<y)]<<j),0)));
 const mult=Array.from({length:13},()=>[]),union=new Uint16Array(12),profiles=[];
 for(let x=0;x<4096;x++)mult[pop[x]].push(x);
 for(const ex of(target===171?[-1]:Array.from({length:12},(_,i)=>i))){
   const cap=K.base.slice();let ok=true;for(let i=0;i<12;i++)for(let j=0;j<i;j++){
    const d=(Q[i]&&Q[j]?9:8)+Number(ex===i||ex===j)-g.codeg[V[i]][V[j]];if(d<0)ok=false;if(d===0){cap[i]&=~(1<<j);cap[j]&=~(1<<i);}}
   if(ok){for(let i=0;i<12;i++)union[i]|=cap[i];profiles.push([ex,cap]);}}
 const st={allLayouts:0,capacityPass:0,exactCalls:0,linkNodes:0};const hits=[];if(!profiles.length)return{id,target,st,hits};
 const masks=maps.map(mm=>{const out=new Uint16Array(4096*12);for(let m=0;m<4096;m++)for(let i=0;i<12;i++)out[12*m+i]=union[i]&~((m>>i&1)?mm[i]&m:0);return out;});
 const temp=new Uint16Array(12),min=new Int8Array(12),allowed=new Int16Array(12),low=new Int8Array(12);
 for(let na=1;na<miss;na++){const nb=miss-na,ea=g.degree[0]+12-na-54,eb=g.degree[1]+12-nb-54;if(ea<0||eb<0)continue;
 for(const a0 of mult[na]){const a=4095^a0,ia=12*a;for(const b0 of mult[nb]){st.allLayouts++;const b=4095^b0,ib=12*b;let ok=true,total=0;
  for(let i=0;i<12;i++){temp[i]=masks[0][ia+i]&masks[1][ib+i];min[i]=raw[i]-(a>>i&1)-(b>>i&1);const d=pop[temp[i]];if(min[i]>d){ok=false;break;}total+=d;}
  if(!ok||total<2*need)continue;st.capacityPass++;
  for(const [ex,cap]of profiles){let canon=true;for(const group of order){let last=-1;for(const i of group)if(i!==ex){const v=(a>>i&1)+2*(b>>i&1);if(v<last){canon=false;break;}last=v;}if(!canon)break;}if(!canon)continue;
   let sum=0;ok=true;for(let i=0;i<12;i++){const add=Number(i===ex),ca=Q[i]?10:11,vi=V[i];if(g.codeg[0][vi]+(a>>i&1)>Math.min(11,ca+ea+add)||g.codeg[1][vi]+(b>>i&1)>Math.min(11,ca+eb+add)){ok=false;break;}
    allowed[i]=temp[i]&cap[i];low[i]=min[i]+add;const d=pop[allowed[i]];if(d<low[i]||low[i]<0){ok=false;break;}sum+=d;}if(!ok||sum<2*need)continue;st.exactCalls++;
   st.linkNodes+=rowSearch(K,allowed,low,need,true,L=>{let link='';for(const[i,j]of g.pairs)link+=i===0?(j===1?0:a>>(j-2)&1):i===1?b>>(j-2)&1:L[i-2]>>(j-2)&1;hits.push([ex,link]);});
  }
 }}}
 hits.sort((a,b)=>a[0]-b[0]||a[1].localeCompare(b[1]));return{id,target,st,hits};
}
module.exports={fast217};
