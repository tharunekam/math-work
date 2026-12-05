'use strict';
// Require mirror symmetry only on [t,277-t]. No assignments are shared between the outer regions.

function partialFrontier(t,withEnds=false){let n=139+t,raw=[],cl=[],seen=new Set(),ids=[];const fixed=(x)=>x===278?true:withEnds&&x>=276?false:undefined;const rep=x=>x<=138?x:277-x<t?139+(277-x):277-x;
 function insert(row){let fold=[];for(const v of row){const x=Math.abs(v)-1,b=fixed(x);if(b!==undefined){if(b===(v>0))return}else fold.push(Math.sign(v)*(1+rep(x)))}fold=[...new Set(fold)].sort((x,y)=>x-y);const k=fold.join(',');if(!seen.has(k)){seen.add(k);ids.push(raw.length);cl.push(fold)}}
 for(const [len,sign] of [[3,-1],[17,1]])for(let d=1;(len-1)*d<279;d++)for(let a=0;a+(len-1)*d<279;a++){const c=Array.from({length:len},(_,j)=>sign*(a+j*d+1));raw.push(c);insert(c)}
 return{n,raw,cl,ids}
}

function hitTree(cl,n,cap=10000000){
 const bits=Array.from({length:n},(_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((v,i)=>[v,i])),single=bits.map(()=>0n),pair=bits.map(()=>bits.map(()=>0n)),pos=[];
 let init=0n;for(const c of cl){if(!c.length)return {action:[-32768],leaves:1,depth:0};if(c[0]>0){pos.push(c.reduce((m,l)=>m|bits[l-1],0n));continue}const x=c.map(l=>-l-1);
 if(x.length===1){init|=bits[x[0]]}else if(x.length===2){single[x[0]]|=bits[x[1]];single[x[1]]|=bits[x[0]]}else if(x.length===3){for(let i=0;i<3;i++){let a=x[i],b=x[(i+1)%3],d=x[(i+2)%3];pair[a][b]|=bits[d];pair[b][a]|=bits[d]}}else throw Error('unexpected negative arity')}
 const action=[];let leaves=0,depth=0;
 function explore(rs,blocked,open){if(action.length>=cap)throw Error("budget "+cap);depth=Math.max(depth,rs.length);let best=18,which=-1,options;for(const i of open){let v=pos[i]&~blocked,h=v,n=0;while(h&&n<best){h&=h-1n;n++}if(n<best){best=n;which=i;options=v;if(!n)break}}
 if(which<0)throw Error('satisfying representative set '+rs.join(','));if(best===0){leaves++;action.push(-which-1);return}action.push(which);
 while(options){const k=options&-options,i=idx.get(k);options-=k;let next=blocked|single[i];for(const j of rs)next|=pair[i][j];explore([...rs,i],next,open.filter(e=>(k&pos[e])===0n));blocked|=k}
 }
 explore([],init,pos.map((_,i)=>i));return {action,leaves,depth}
}

function independent(t,ends,words){
 const n=139+t,bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),idx=new Map(bit.map((v,i)=>[v,i])),orbits=Array.from({length:n},()=>[]);const fixed=x=>x===278?1:ends&&(x===276||x===277)?-1:0;const rep=x=>x<139?x:x>=278-t?139+(277-x):277-x;for(let x=0;x<278;x++)if(!fixed(x))orbits[rep(x)].push(x);
 const edges=[],seen=new Set();for(let d=1;16*d<279;d++)for(let a=0;a+16*d<279;a++){let m=0n,sat=false;for(let j=0;j<17;j++){let x=a+j*d;if(fixed(x)===1)sat=true;else if(!fixed(x))m|=bit[rep(x)]}if(!sat&&!seen.has(m)){edges.push(m);seen.add(m)}}
 const conflicts=xs=>{for(let a of xs)for(let b of xs)if(a<b&&xs.includes(2*b-a))return true;return false};const unit=bit.map(()=>0n),pair=bit.map(()=>bit.map(()=>0n));let off=0n;for(let i=0;i<n;i++)if(conflicts([278,...orbits[i]]))off|=bit[i];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){if(conflicts([278,...orbits[i],...orbits[j]])){unit[i]|=bit[j];unit[j]|=bit[i]}for(let x of orbits[i])for(let y of orbits[j]){let a=Math.min(x,y),b=Math.max(x,y);for(let z of [2*a-b,2*b-a,...((a+b)%2===0?[(a+b)/2]:[])])if(0<=z&&z<278&&!fixed(z))pair[i][j]|=bit[rep(z)]}pair[j][i]=pair[i][j]}
 let cursor=0,leaves=0,maxDepth=0;function traverse(r,blocked){maxDepth=Math.max(maxDepth,r.length);if(cursor>=words.length)throw Error('truncated trace');let tag=words[cursor++],p=edges[tag<0?-1-tag:tag];if(p===undefined||r.some(i=>!!(p&bit[i])))throw Error('unsound positive row');let opts=p&~blocked;if((tag<0)!==(opts===0n))throw Error('invalid terminal');if(!opts){leaves++;return}while(opts){let v=opts&-opts,i=idx.get(v);opts-=v;let nblock=blocked|unit[i];for(const j of r)nblock|=pair[i][j];traverse([...r,i],nblock);blocked|=v}}
 traverse([],off);if(cursor!==words.length)throw Error('trailing data');return {words:cursor,terminal:leaves,maxDepth,openPositiveRows:edges.length}
}

function run(t,ends,cap=1e7){const f=partialFrontier(t,ends),tree=hitTree(f.cl,f.n,cap),audit=independent(t,ends,tree.action),hash=(bytes=>require('node:crypto').createHash('sha256').update(bytes).digest('hex')),buffer=new Uint8Array(audit.words*2);tree.action.forEach((x,i)=>{buffer[2*i]=x&255;buffer[2*i+1]=x>>8&255});if(audit.terminal!==tree.leaves||audit.maxDepth!==tree.depth)throw Error('mismatched replays');return {t,centralInterval:[t,277-t],mirroredSites:278-2*t,finalTwoBlue:ends,original279Rows:f.raw.length,representativeVariables:f.n,uniqueSimplifiedRows:f.cl.length,...audit,SHA256Int16LE:hash(buffer)}}

if(require.main===module) console.log(JSON.stringify(run(Number(process.argv[2]),process.argv[3]==='true',Number(process.argv[4]||10000000)),null,2));
module.exports={partialFrontier,independent,hitTree,run};