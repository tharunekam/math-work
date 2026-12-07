'use strict';
const {profiles}=require('../clique-boundary-residues/seven-boundary-profile.cjs');
function census(){
  const triples=[],pairs=[];
  for(let z=0;z<64;z++){const e=z.toString(2).replace(/0/g,'').length;if(e===3)triples.push(z);if(e===2)pairs.push(z)}
  const pairRows=pairs.map(p=>triples.reduce((s,t,i)=>(p&t)===p?s|1<<i:s,0));
  const linkRows=Array.from({length:6},(_,i)=>pairs.reduce((s,t,j)=>(t&(1<<i))?s|1<<j:s,0));
  const fullNew=new Uint8Array(32768);
  for(let L=0;L<32768;L++)for(const row of linkRows)if((row&L)===row)fullNew[L]++;
  const weights=new Map();
  let last=-1,reversed=0,baseDisjoint=0,oldFull=0;
  const summary=profiles((F,L,weight,e,score,one,two,three,pop)=>{
    if(last!==F){
      last=F;reversed=0;oldFull=0;
      for(let i=0;i<20;i++)if(F&(1<<i))reversed|=1<<(19-i);
      baseDisjoint=pop[F&reversed]/2;
      for(let i=0;i<15;i++)if((F&pairRows[i])===pairRows[i])oldFull|=1<<i;
    }
    const s=pop[L&oldFull]+fullNew[L];
    const p0=baseDisjoint+pop[reversed&one]+pop[reversed&two]+pop[reversed&three];
    const p2=4*e-score/2,p1=e*(e-1)/2-p0-p2;
    if(p1<0||p1>=256||p0>=64||s>=32)throw Error('moment out of supported range');
    const key=((e*32+s)*64+p0)*256+p1;
    weights.set(key,(weights.get(key)||0)+weight);
  });
  const rows=[...weights].sort((a,b)=>a[0]-b[0]).map(([k,w])=>[k>>>19,k>>>14&31,k>>>8&63,k&255,w]);
  if(summary.extensions!==13051375||summary.labelledExtensions!==6328684392||rows.reduce((v,r)=>v+r[4],0)!==summary.labelledExtensions)throw Error('incomplete physical roster');
  return {parent_classes:summary.parents,raw:summary.extensions,labelled:summary.labelledExtensions,columns:['edges','five_stars','disjoint_pairs','one_vertex_pairs','labelled'],rows};
}
module.exports={census};
if(require.main===module)console.log(JSON.stringify(census()));
