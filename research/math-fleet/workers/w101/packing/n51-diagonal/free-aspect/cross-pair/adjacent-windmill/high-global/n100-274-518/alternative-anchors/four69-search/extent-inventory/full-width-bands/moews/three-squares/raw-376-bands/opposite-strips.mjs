import {boundaryRoots,projectionEngine,recoverRect} from './optional-strip-projection.mjs';
export function oppositeStrips(W,H,L,open,cap=50000){
 const labels=L.filter(k=>k<=H&&k<=W),keep=new Set(open),bank=[],index=new Map();let ord=0;boundaryRoots(W,H,labels,arr=>{if(keep.has(ord)){const mask=arr.reduce((q,c)=>q|1n<<BigInt(c>>1),0n);bank.push({id:ord,c:arr.slice(),mask});}ord++;});
 if(bank.length!==open.length)throw Error('root ordinals');const engine=projectionEngine(W,H,labels,Math.min(H,103));const out={height:H,starts:bank.length,disjoint:0,dead:0,capped:[],geometryLimited:[],projections:0,nodes:0,physical:[]};
 for(let i=0;i<bank.length;i++)for(let j=i+1;j<bank.length;j++){const a=bank[i],b=bank[j];if(a.mask&b.mask)continue;out.disjoint++;
  const byLabel=new Map(b.c.map(c=>[c>>1,c])),due=new Map(),deadlines=[];for(const c of b.c){const x=W-labels[c>>1]-(c%2);deadlines.push([x,c>>1]);if(!due.has(x))due.set(x,[]);due.get(x).push(c);}
  const hint=(x,grp)=>{for(const c of grp){const w=labels[c>>1]+(c%2),b=byLabel.get(c>>1);if(b!==undefined&&(b!==c||x+w!==W))return false;if(x+w===W&&b===undefined)return false;}return (due.get(x)||[]).every(c=>grp.includes(c));};
  let possible=false;const z=engine.run(a.c,cap,{optional:true,hint,deadlines,accept:q=>{out.projections++;const r=recoverRect(W,H,labels,q,100000);if(r.limited){possible=true;out.geometryLimited.push([a.id,b.id]);}if(r.answer)out.physical.push({left:a.id,right:b.id,tiles:r.answer});return !!r.answer;}});
  out.nodes+=z.nodes;if(z.status==='limit')out.capped.push([a.id,b.id]);else if(!possible&&z.status==='exhausted')out.dead++;}
 return out;
}
