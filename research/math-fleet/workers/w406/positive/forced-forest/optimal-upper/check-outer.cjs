"use strict";
function verifyShiftedOuter(src,ar,recover,shift) {
 const source=src.split('namespace MathFleet.W114.ZeroThree.Branch61Compact')[1].split('end MathFleet.W114.ZeroThree.Branch61Compact')[0];
 const array=name=>source.match(new RegExp('private def '+name+'[^\\n]+?#\\[([^\\n]*?)\\]'))[1].split(',').map(BigInt);
 const factor=array('factors'), cutoffs=array('cutoffs');
 const literals=[...source.match(/private def explicitPrices[^\n]+#(\[\[[^\n]*\]\])/)[1].matchAll(/\[([\d,]+)\]/g)].map(m=>m[1].split(',').map(BigInt));
 const block=/^private lemma (\w+) : (V|Fact) (0x[0-9a-f]+|\([^\n]*?\)) := C (0x[0-9a-f]+|0) \[((?:A [\w]+(?:,A [\w]+)*)?)\]$/gm;
 const pair=new Map(),result={decisions:0,rows:0,terminal:0,nonterminal:0,cut_hits:0,edges:0,minimum_level:100,by_level:{},max_local:0};
 const key=s=>[s[0],s[1],s[2],...s[3]].join('/'),ceil=(a,b)=>(a+b-1n)/b;
 for(const m of source.matchAll(block)){
   let root;
   if(m[2]==='V'){
     const d=BigInt(m[3]),xs=[];let code=d>>14n;
     while(code>0n){const id=code%128n;if(id<1n||id>factor.length)throw Error('Bad factor');xs.push(factor[Number(id)-1]);code>>=7n}
     if(xs.length>9)throw Error('Bad factor list');root=[Number(d%64n)-shift,xs.reduce((a,b)=>a>b?a:b,0n),1n<<(d/64n%256n),xs];
   }else{
     const a=m[3].match(/^\((\d+),(\d+),(\d+),\[([\d,]+)\]\)$/);
     root=[Number(a[1])-shift,BigInt(a[2]),BigInt(a[3]),a[4].split(',').map(BigInt)];
   }
   const cuts=new Set((m[5]?m[5].split(',').map(v=>v.slice(2)):[]).map(name=>pair.get(name)));
   if(cuts.has(undefined))throw Error('Forward edge');
   let local=0;
   function visit(s,cursor){
     const [level,b,D,xs]=s;
     if(level<1)throw Error('Invalid shifted fuel');
     if(cuts.has(key(s))){result.cut_hits++;return cursor}
     local++; result.rows++;result.by_level[level]=(result.by_level[level]||0)+1;
     result.minimum_level=Math.min(result.minimum_level,level);
     const twice=6n*xs.reduce((a,f)=>a*f,1n);
     if(D>=twice){result.terminal++;return cursor}
     result.nonterminal++;
     const head=cursor%2048n,op=Number(head%256n),mode=Number((head/256n)%4n),z=op?cutoffs[op-1]:b+1n,slack=twice-D;
     let next=cursor/2048n;
     const h0=ceil(128n*BigInt(xs.length+1)*twice,slack),H=[h0,4n*(b+1n),1024n].reduce((a,b)=>a>b?a:b)*(head<1024n?1n:16n);
     const M=1n<<BigInt(23+ceil(twice,slack).toString(2).length);
     const prices=mode===3?literals[Number(next%64n)]:recover(xs,z,H,M,mode,ar.comp);
     if(mode===3)next/=64n;
     const bad=ar.price(b,D,xs,z,H,M,prices);if(bad)throw Error('Failed '+bad+' at '+key(s));
     const children=ar.successor(b,D,xs,z);result.edges+=children.length;
     for(const ch of children)next=visit([level-1,...ch],next);
     return next;
   }
   const left=visit(root,BigInt(m[4]));if(left)throw Error('Unconsumed row packet');
   pair.set(m[1],key(root));result.decisions++;result.max_local=Math.max(result.max_local,local);
 }
 if(result.decisions!==171||result.cut_hits!==167||result.edges+4!==result.rows)throw Error('Inner topology mismatch');
 return result;
}
module.exports={verifyShiftedOuter};