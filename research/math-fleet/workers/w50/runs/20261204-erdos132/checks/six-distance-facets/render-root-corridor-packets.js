'use strict';
function arrange(polys,result){const bays=result.boxes.map(b=>({lo:b.l,hi:b.r,isBay:true,sign:0,exclusions:b.excludedSigns}));
 const gaps=result.segments.map(([lo,hi,sign])=>({lo,hi,isBay:false,sign,exclusions:[]}));
 const cells=[...bays,...gaps].sort((a,b)=>BigInt(a.lo)<BigInt(b.lo)?-1:1);
 return {den:String(1n<<BigInt(result.bits)),inputs:polys,carrier:result.carrier,quotients:result.quotients,cells,cutoff:result.tail[0],tailSign:result.tail[1]};}
function replayRootPacket(T){
 const big=p=>p.map(BigInt),poly=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)),sc=(p,a)=>p.map(x=>x*a);
 function mul(p,q){const a=Array(Math.max(0,p.length+q.length-1)).fill(0n);p.forEach((v,i)=>q.forEach((w,j)=>a[i+j]+=v*w));return a;}
 function power(p,n){let r=[1n];while(n){if(n%2)r=mul(r,p);p=mul(p,p);n=Math.floor(n/2);}return r;}
 function hom(p,num,den){let r=[];for(let i=0;i<p.length;i++)r=poly(r,sc(mul(power(num,i),power(den,p.length-i)),p[i]));return r;}
 function signed(p,s){return (s===1||s===-1)&&p[0]*BigInt(s)>0n&&p.every(v=>v*BigInt(s)>=0n);}
 function eq(p,q){return poly(p,sc(q,-1n)).every(x=>x===0n);}
 const D=BigInt(T.den),G=big(T.carrier),f=T.inputs.map(big),carrier=mul(G,[0n,-1n,1n]);if(D<=0n||f.length!==T.quotients.length)throw Error('base table');
 f.forEach((p,i)=>{if(!eq(mul(p,big(T.quotients[i])),power(carrier,p.length-1)))throw Error('root coverage division');});
 const g=hom(G,[0n,1n],[D]);let start=0n;
 for(const cell of T.cells){const l=BigInt(cell.lo),h=BigInt(cell.hi);if(start!==l||l>=h)throw Error('gap in partition');start=h;
  if(!cell.isBay){if(!signed(hom(G,[l,h],[D,D]),cell.sign))throw Error('uncertified gap');continue;}
  let a=0n,b=0n,c=0n,d=0n;for(let j=g.length-1;j>=0;j--){const p=g[j],aa=p+(a<0n?h:l)*a,bb=p+(b<0n?l:h)*b,cc=a+(c<0n?h:l)*c,dd=b+(d<0n?l:h)*d;a=aa;b=bb;c=cc;d=dd;}
  if(c<=0n&&d>=0n)throw Error('no root uniqueness');if(cell.exclusions.length!==f.length)throw Error('wrong hue flags');cell.exclusions.forEach((s,i)=>{if(s&&!signed(hom(f[i],[l,h],[D,D]),s))throw Error('wrong root-exclusion flag');});
 }
 if(start!==BigInt(T.cutoff)||!signed(hom(G,[start,1n],[D]),T.tailSign))throw Error('uncertified unbounded tail');return true;
}
function renderRootPacket(T,id){const list=(a,f=String)=>'['+a.map(f).join(',')+']',rows=list(T.cells,c=>'⟨'+c.lo+','+c.hi+','+c.isBay+','+c.sign+','+list(c.exclusions)+'⟩'),key='r'+String(id).padStart(4,'0');
 const packet='⟨'+T.den+','+list(T.inputs,p=>list(p))+','+list(T.carrier)+','+list(T.quotients,p=>list(p))+',\n  '+rows+','+T.cutoff+','+T.tailSign+'⟩';
 return 'import RealRootCoverCore\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace Erdos132.RealRootCover.Cases\nopen Erdos132.RealRootCover\n\ndef '+key+' : Packet :=\n  '+packet+'\n\ntheorem '+key+'_valid : valid '+key+' = true := by decide\nend Erdos132.RealRootCover.Cases\n#print axioms Erdos132.RealRootCover.Cases.'+key+'_valid\n';}
module.exports={arrange,replayRootPacket,renderRootPacket};
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),roots=require('./seven-real-root-corridors.js'),shard=Number(process.argv[2]),dir=process.argv[3],count=Number(process.argv[4]||16);
 if(!dir||!Number.isInteger(shard)||shard<0||shard>=count)throw Error('bad shard');fs.mkdirSync(dir,{recursive:true});
 const rows=[...read('seven-lower-model-cover.json').map(r=>({idx:r.sourceIndex,eliminants:r.eliminants})),...Array.from({length:8},(_,k)=>read('seven-rigid-gram-cover-'+k+'.json')).flat()].sort((a,b)=>a.idx-b.idx);if(rows.length!==389)throw Error('missing systems');
 const manifest=[];for(const r of rows.filter((w,i)=>i%count===shard)){const t=arrange(r.eliminants,roots(r.eliminants));replayRootPacket(t);
  const name='RealRootWord'+String(r.idx).padStart(4,'0'),src=renderRootPacket(t,r.idx);fs.writeFileSync(path.join(dir,name+'.lean'),src);fs.writeFileSync(path.join(dir,name+'.json'),JSON.stringify(t)+'\n');
  manifest.push({idx:r.idx,carrierDegree:t.carrier.length-1,bays:t.cells.filter(z=>z.isBay).length,gaps:t.cells.filter(z=>!z.isBay).length,sourceBytes:Buffer.byteLength(src)});}
 fs.writeFileSync(path.join(dir,'trace-manifest.json'),JSON.stringify(manifest)+'\n');console.log(JSON.stringify(manifest));}
