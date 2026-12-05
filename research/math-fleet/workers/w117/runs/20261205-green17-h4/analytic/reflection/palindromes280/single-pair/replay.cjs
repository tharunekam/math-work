'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
function placementList(){const edges=[];for(let d=1;16*d<278;d++)for(let a=0;a+16*d<278;a++)edges.push({a,d,sites:Array.from({length:17},(_,j)=>a+j*d)});const out=[];for(let h=0;h<139;h++){const masks=new Map();for(const e of edges){if(!e.sites.includes(h)||!e.sites.includes(277-h))continue;const blue=[...new Set(e.sites.map(x=>Math.min(x,277-x)).filter(x=>x!==h))].sort((a,b)=>a-b);const key=blue.join(',');if(!masks.has(key))masks.set(key,{h,a:e.a,d:e.d,blue})}for(const datum of masks.values())for(const redLeft of [false,true])out.push({...datum,redLeft})}return out}
function oneFormula(parameter){
 const {h,redLeft,blue}=parameter,off=new Set(blue),seen=new Set(),cl=[];
 function simplify(row){let result=[];for(const l of row){const x=Math.abs(l)-1,rep=Math.min(x,277-x);let b=null;if(x===278)b=true;else if(rep===h)b=(x===h)===redLeft;else if(off.has(rep))b=false;
 if(b===null)result.push(Math.sign(l)*(rep+1));else if(b===(l>0))return}
 result=[...new Set(result)].sort((a,b)=>a-b);const id=result.join(',');if(!seen.has(id)){seen.add(id);cl.push(result)}}
 for(const [len,sign]of [[3,-1],[17,1]])for(let d=1;(len-1)*d<279;d++)for(let a=0;a+(len-1)*d<279;a++)simplify(Array.from({length:len},(_,j)=>sign*(a+j*d+1)));return cl
}
function hitTree(cl){
 const bits=Array.from({length:140},(_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((v,i)=>[v,i])),single=bits.map(()=>0n),pair=bits.map(()=>bits.map(()=>0n)),pos=[];
 let init=0n;for(const c of cl){if(!c.length)return {action:[-32768],leaves:1,depth:0};if(c[0]>0){pos.push(c.reduce((m,l)=>m|bits[l-1],0n));continue}const x=c.map(l=>-l-1);
 if(x.length===1){init|=bits[x[0]]}else if(x.length===2){single[x[0]]|=bits[x[1]];single[x[1]]|=bits[x[0]]}else if(x.length===3){for(let i=0;i<3;i++){let a=x[i],b=x[(i+1)%3],d=x[(i+2)%3];pair[a][b]|=bits[d];pair[b][a]|=bits[d]}}else throw Error('unexpected negative arity')}
 const action=[];let leaves=0,depth=0;
 function explore(rs,blocked,open){depth=Math.max(depth,rs.length);let best=18,which=-1,options;for(const i of open){let v=pos[i]&~blocked,h=v,n=0;while(h&&n<best){h&=h-1n;n++}if(n<best){best=n;which=i;options=v;if(!n)break}}
 if(which<0)throw Error('satisfying representative set '+rs.join(','));if(best===0){leaves++;action.push(-which-1);return}action.push(which);
 while(options){const k=options&-options,i=idx.get(k);options-=k;let next=blocked|single[i];for(const j of rs)next|=pair[i][j];explore([...rs,i],next,open.filter(e=>(k&pos[e])===0n));blocked|=k}
 }
 explore([],init,pos.map((_,i)=>i));return {action,leaves,depth}
}
function auditOne(parameter,words){
 const n=139,{h,redLeft}=parameter, mirrors=i=>[i,277-i], fixedRed=new Set([278,redLeft?h:277-h]),fixedBlue=new Set([redLeft?277-h:h,...parameter.blue.flatMap(mirrors)]);
 const bits=Array.from({length:n},(_,i)=>1n<<BigInt(i)),index=new Map(bits.map((v,i)=>[v,i])),mask=i=>bits[Math.min(i,277-i)],edges=[],seen=new Set();
 for(let delta=1;16*delta<279;delta++)for(let a=0;a+16*delta<279;a++){
   let m=0n,hit=false;
   for(let t=0;t<17;t++){const x=a+t*delta;if(fixedRed.has(x)){hit=true;break}if(!fixedBlue.has(x))m|=mask(x)}
   if(!hit&&!seen.has(m)){seen.add(m);edges.push(m)}
 }
 if(edges.includes(0n)){if(words.length!==1||words[0]!==-32768)throw Error('immediate clause witness');return {words:1,leaves:1}}
 function triple(xs){for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++)for(let k=j+1;k<xs.length;k++){const a=xs[i],b=xs[j],c=xs[k];if(a===b||a===c||b===c)continue;if(a+b===2*c||a+c===2*b||b+c===2*a)return true}return false}
 function thirds(a,b){const lo=Math.min(a,b),hi=Math.max(a,b);if(lo===hi)return [];return [2*lo-hi,2*hi-lo,...((lo+hi)%2===0?[(lo+hi)/2]:[])].filter(z=>0<=z&&z<278)}
 const live=bits.map((_,i)=>i).filter(i=>i!==h&&!parameter.blue.includes(i)),fr=[...fixedRed],sing=bits.map(()=>0n),pair=bits.map(()=>bits.map(()=>0n));let initial=0n;
 for(const i of live)if(triple([...fr,...mirrors(i)]))initial|=bits[i];
 for(const i of live)for(const j of live){if(i>=j)continue;if(triple([...fr,...mirrors(i),...mirrors(j)])){sing[i]|=bits[j];sing[j]|=bits[i]}for(const x of mirrors(i))for(const y of mirrors(j))for(const z of thirds(x,y))pair[i][j]|=mask(z);pair[j][i]=pair[i][j]}
 let cur=0,leaves=0;
 function visit(red,off){if(cur>=words.length)throw Error('short branch proof');let v=words[cur++],q=v<0?-1-v:v;if(q<0||q>=edges.length)throw Error('missing positive row');let e=edges[q];if(red.some(i=>(bits[i]&e)!==0n))throw Error('branch on satisfied row');
 let opts=e&~off;if((v<0)!==(opts===0n))throw Error('invalid child count');if(!opts){leaves++;return}
 while(opts){let b=opts&-opts,i=index.get(b);opts-=b;let nb=off|sing[i];for(const j of red)nb|=pair[i][j];visit([i,...red],nb);off|=b}}
 visit([],initial);if(cur!==words.length)throw Error('unused data');return {words:cur,leaves}
}
const rows=placementList();
if(rows.length!==476||new Set(rows.map(row=>row.h)).size!==33)throw Error('cover cardinality');
if(require.main===module){
 const first=Number(process.argv[2]??0),last=Number(process.argv[3]??476);
 if(!Number.isInteger(first)||!Number.isInteger(last)||first<0||last>476||first>=last)throw Error('input range');
 for(let id=first;id<last;id++){
  const par=rows[id],r=hitTree(oneFormula(par)),v=auditOne(par,r.action),b=Buffer.alloc(2*r.action.length);r.action.forEach((x,k)=>b.writeInt16LE(x,2*k));if(v.leaves!==r.leaves||v.words!==r.action.length)throw Error('replay');
  if(process.argv[4]){fs.mkdirSync(process.argv[4],{recursive:true});fs.writeFileSync(process.argv[4]+'/case'+id+'.i16le',b)}
  console.log(JSON.stringify({id,...par,words:v.words,leaves:v.leaves,depth:r.depth,sha256:crypto.createHash('sha256').update(b).digest('hex')}));
 }
}
