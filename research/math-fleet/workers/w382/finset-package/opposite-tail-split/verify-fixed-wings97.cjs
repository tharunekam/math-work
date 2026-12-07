'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const input=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
function saturatedExtensions(width,innerWidth,boards,k){
 const gap=width-innerWidth,results=new Map();let tested=0,extensions=0;const byOffset=[];
 function physical(w){for(let d=1n;3n*d<BigInt(width);d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;return true}
 for(let start=0;start<=gap;start++){const bits=[];for(let j=0;j<width;j++)if(j<start||j>=start+innerWidth)bits.push(1n<<BigInt(j));
  const additions=[];function choose(i,left,mask){if(!left){additions.push(mask);return}for(let q=i;q<=gap-left;q++)choose(q+1,left-1,mask|bits[q])}choose(0,k,0n);let count=0;
  for(const str of boards){const inner=BigInt(str)<<BigInt(start);for(const a of additions){tested++;const w=inner|a;if(!physical(w))continue;extensions++;count++;const s=String(w);results.set(s,(results.get(s)||[]).concat(start))}}
  byOffset.push(count);
 }
 return {width,innerWidth,boards:boards.length,k,tested,extensions,byOffset,found:[...results].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)}
}

function boundary97(){
 const width=97,m=7,table=[],raw=[],freq={};const pop=n=>n.toString(2).split('1').length-1;
 const caps=[[90,40,39],[91,41,40],[92,41,41],[93,42,41],[94,42,42],[95,42,42],[96,42,42]];
 for(let a=0;a<128;a++)for(let b=0;b<128;b++){
   const w=BigInt(a)|(BigInt(b)<<90n);let free=true;for(let d=1n;3n*d<97n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))free=false;if(!free)continue;
   const pass=[true,true];
   for(const [n,old,max] of caps){for(let i=0;i<=width-n;i++){
     const removed=Number(w&((1n<<BigInt(i))-1n))+0;const outside=pop(removed)+pop(w>>BigInt(i+n));
     if(43-outside>old)pass[0]=false;if(43-outside>max)pass[1]=false;
   }}
   if(pass[0])raw.push([a,b]);if(pass[1]){table.push([a,b]);const k=pop(a)+','+pop(b);freq[k]=(freq[k]||0)+1}
 }
 return {rows:table,original:raw.length,freq};
}

function makeLanes(head,centre){const groups=[];for(let p=0;p<2;p++){
 let fixed=0;const vars=[];for(let j=0;j<26;j++){const i=2*j+p;if(i<7){if((head>>i)&1)fixed|=1<<j}else if(i>=45){if((centre>>(i-45))&1)fixed|=1<<j}else vars.push(1<<j)}
 const lists=Array.from({length:27},()=>[]);function walk(i,x,n){if(i===vars.length){lists[n].push(x);return}walk(i+1,x,n);const z=x|vars[i];for(let d=1;3*d<26;d++)if(z&(z>>>d)&(z>>>(2*d))&(z>>>(3*d)))return;walk(i+1,z,n+1)}
 const isFree=Array.from({length:8},(_,i)=>i+1).every(d=>!(fixed&(fixed>>>d)&(fixed>>>(2*d))&(fixed>>>(3*d))));if(isFree)walk(0,fixed,fixed.toString(2).replace(/0/g,'').length);groups.push(lists)}
 return groups}

function fibreHalves(head,centre,outerPop,emit){
 const laneData=makeLanes(head,centre),middlePop=centre.toString(2).replace(/0/g,'').length,target=outerPop+middlePop,words=[];let raw=0;
 function columns(rows,n){const bins=Array.from({length:n},()=>new Uint32Array(Math.ceil(rows.length/32)));for(let j=0;j<rows.length;j++)for(let m=rows[j];m;m&=m-1)bins[31-Math.clz32(m&-m)][j>>>5]|=1<<(j&31);return bins.map(b=>BigInt('0x'+Array.from(b).reverse().map(n=>n.toString(16).padStart(8,'0')).join('')))}
 function spread(w,p){let value=0;for(let k=p;k<45;k+=2)if(w&(1<<(k>>1)))value+=2**k;return value}
 for(let a=Math.max(0,target-26);a<=Math.min(26,target);a++){const sets=[laneData[0][a],laneData[1][target-a]];if(sets.some(s=>!s?.length))continue;const p=Number(sets[1].length<sets[0].length),q=1-p,left=sets[p],right=sets[q],cols=columns(right,26),full=(1n<<BigInt(right.length))-1n,pairs=new Map();
 raw+=left.length*right.length;for(let d=1;3*d<52;d+=2)for(let z=0;z+3*d<52;z++){let key=0,bad=full;for(let i=z;i<=z+3*d;i+=d)if(i%2===p)key|=1<<(i>>1);else bad&=cols[i>>1];if(bad)pairs.set(key,(pairs.get(key)||0n)|bad)}
 const rows=[...pairs],converted=right.map(w=>spread(w,q));
 for(const x of left){let v=full;for(const [mask,bad] of rows)if((x&mask)===mask){v&=~bad;if(!v)break}if(!v)continue;const u=spread(x,p),hex=v.toString(16);for(let i=hex.length,j=0;i>0;i-=8,j+=32){let b=parseInt(hex.slice(Math.max(0,i-8),i),16)>>>0;while(b){let k=j+31-Math.clz32(b&-b);emit(u+converted[k]);b=(b&(b-1))>>>0}}}
 }
 return {words,raw};
}

function joinPhysical(centre,left,right){
 if(!left.length||!right.length)return {left:left.length,right:right.length,raw:left.length*right.length,visits:0,applied:0,boards:[]};
 const span=1<<22,l=x=>x%span,h=x=>Math.floor(x/span),count=right.length,chunk=Math.ceil(count/32);
 const vectors=Array.from({length:45},()=>new Uint32Array(chunk));for(let j=0;j<count;j++){for(const [portion,start] of [[l(right[j]),0],[h(right[j]),22]])for(let v=portion;v;v&=v-1)vectors[start+31-Math.clz32(v&-v)][j>>5]|=1<<(j&31)}
 const planes=vectors.map(v=>BigInt('0x'+Array.from(v).reverse().map(n=>n.toString(16).padStart(8,'0')).join('')));
 const full=(1n<<BigInt(count))-1n,groups=new Map();
 for(let d=1;3*d<97;d++)for(let a=0;a+3*d<97;a++){
  if(a>=45||a+3*d<52)continue;let key=0,bad=full;
  for(let i=a;i<=a+3*d;i+=d){if(i<45)key+=2**i;else if(i<52){if(!(centre&(1<<(i-45))))bad=0n;}else bad&=planes[96-i]}
  if(bad)groups.set(key,(groups.get(key)||0n)|bad);
 }
 const guards=[...groups].map(([k,bad])=>{let weight=0;for(const c of bad.toString(16))weight+=Number('0112122312232334'[parseInt(c,16)]);return {a:l(k),b:h(k),bad,weight}}).sort((u,v)=>v.weight-u.weight);
 const sorted=left.slice().sort((a,b)=>a-b);const n=sorted.length,max=2*n;
 const la=new Uint32Array(max),ha=new Uint32Array(max),first=new Int32Array(max),second=new Int32Array(max);let used=0;
 function trie(i,j){const id=used++;if(j===i+1){la[id]=l(sorted[i]);ha[id]=h(sorted[i]);first[id]=-i-1;return id}const from=sorted[i],to=sorted[j-1],xd=h(from)^h(to),d=xd?22+31-Math.clz32(xd):31-Math.clz32(l(from)^l(to)),cut=(Math.floor(from/2**d)+1)*2**d;let a=i,b=j;while(a<b){const m=(a+b)>>1;if(sorted[m]<cut)a=m+1;else b=m}const x=trie(i,a),y=trie(a,j);first[id]=x;second[id]=y;la[id]=la[x]&la[y];ha[id]=ha[x]&ha[y];return id}
 const root=trie(0,n),boards=[];let visits=0,applied=0;
 function visit(t,pl,ph,live){visits++;const low=la[t],high=ha[t];for(const g of guards)if((low&g.a)===g.a&&(high&g.b)===g.b&&((pl&g.a)!==g.a||(ph&g.b)!==g.b)){live&=~g.bad;applied++;if(!live)return}
  if(first[t]>=0){visit(first[t],low,high,live);visit(second[t],low,high,live);return}
  const x=sorted[-first[t]-1],hex=live.toString(16);for(let i=hex.length,off=0;i>0;i-=8,off+=32){let rem=parseInt(hex.slice(Math.max(0,i-8),i),16)>>>0;while(rem){let idx=off+31-Math.clz32(rem&-rem);rem=(rem&(rem-1))>>>0;let z=BigInt(x)|(BigInt(centre)<<45n),rw=BigInt(right[idx]);for(let j=0;j<45;j++)if(rw&(1n<<BigInt(j)))z|=1n<<BigInt(96-j);for(let d=1n;3n*d<97n;d++)if(z&(z>>d)&(z>>(2n*d))&(z>>(3n*d)))throw Error('physical mismatch');boards.push(String(z))}}
 }
 visit(root,0,0,full);return {left:n,right:count,raw:n*count,visits,applied,boards};
}

function screen(head,centre,oppositeHead){
 let tail=0;for(let i=0;i<7;i++)tail=(tail<<1)|((oppositeHead>>i)&1);const clauses=[];
 for(let d=1;3*d<97;d++)for(let a=0;a+3*d<97;a++){
   if(a>=45||a+3*d<52)continue;let key=0,active=true;
   for(let i=a;i<=a+3*d;i+=d){if(i<45)key+=2**i;else if(i<52){if(!(centre&(1<<(i-45))))active=false}else if(i>=90){if(!(tail&(1<<(i-90))))active=false}else active=false}
   if(active)clauses.push([key%(1<<22),Math.floor(key/(1<<22))])
 }
 return w=>{const lo=w%(1<<22),hi=Math.floor(w/(1<<22));for(const [l,h] of clauses)if((lo&l)===l&&(hi&h)===h)return false;return true}
}

function verifyCentre(centre){
 let reverse=0;for(let i=0;i<7;i++)reverse=(reverse<<1)|((centre>>i)&1);
 const target=43-centre.toString(2).replace(/0/g,'').length,total=[],boards=[];
 function test(cc,opp,hi,flipped){const predHigh=screen(55,opp,55),predLow=screen(55,cc,55),high=[];const hg=gen(55,opp,hi,w=>{if(predHigh(w))high.push(w)});let hl=0,all=0,visits=0,applied=0,chunk=[];const found=[];function end(){if(!chunk.length)return;const row=join(cc,chunk,high);visits+=row.visits;applied+=row.applied;for(const str of row.boards){let w=BigInt(str),value=w;if(flipped){value=0n;for(let i=0;i<97;i++)if(w&(1n<<BigInt(i)))value|=1n<<BigInt(96-i)}found.push(String(value))}chunk=[]}
 if(high.length){gen(55,cc,target-hi,w=>{all++;if(predLow(w)){hl++;chunk.push(w);if(chunk.length>=30000)end()}});end()}
 total.push({left:flipped?hi:target-hi,right:flipped?target-hi:hi,high:high.length,highParityPairs:hg.raw,low:hl,lowBeforeScreen:all,pairs:hl*high.length,visits,applied,found:found.length});boards.push(...found)}
 for(let hi=Math.ceil(target/2);hi<=24;hi++){test(centre,reverse,hi,false);if(hi*2!==target)test(reverse,centre,hi,true)}
 if(new Set(boards).size!==boards.length)throw Error('duplicate');return {centre,rows:total,boards};
}

const gen=fibreHalves,join=joinPhysical;
const receipt=input('FixedWings97.json');
const pop=w=>w.toString(2).replace(/0/g,'').length;
function reversal(n,k){let t=0;for(let i=0;i<k;i++)t=2*t+((n>>i)&1);return t;}
function free(word){for(let d=1n;3n*d<97n;d++)if(word&(word>>d)&(word>>(2n*d))&(word>>(3n*d)))return false;return true;}
function main(){
 const prior=input('catalogue40.json'),next=input('six-ends93.json');
 const windows=[saturatedExtensions(97,90,prior.boards,3),saturatedExtensions(97,91,prior.extremizers91,2),saturatedExtensions(97,93,next.all42,1)];
 assert.deepEqual(windows,receipt.windows);
 const boundary=boundary97();
 const reps=new Set(boundary.rows.map(([a,b])=>Math.min(128*a+b,128*reversal(b,7)+reversal(a,7))));
 assert.deepEqual([boundary.original,boundary.rows.length,reps.size,boundary.rows.filter(([a,b])=>a===reversal(b,7)).length],[1476,500,260,20]);
 const marks=55n|(118n<<90n);
 const all=Array.from({length:128},(_,i)=>i).filter(i=>(i&65)===65&&free(marks|(BigInt(i)<<45n)));
 const centres=receipt.centres.map(r=>r.centre);
 const covered=new Set(centres.flatMap(i=>[i,reversal(i,7)]));
 assert.deepEqual([...covered].sort((a,b)=>a-b),all);
 assert.deepEqual(all,receipt.reflectionClass.centres);
 const selected=process.argv.length>2?process.argv.slice(2).map(Number):centres;
 for(const c of selected){assert.ok(centres.includes(c));const row=verifyCentre(c);assert.deepEqual(row,receipt.centres.find(r=>r.centre===c));
  for(const side of new Set([c,reversal(c,7)])){
   for(let hi=25;hi<=43-pop(BigInt(c))-5;hi++)fibreHalves(55,side,hi,()=>{throw Error('uncovered large half at '+[side,hi])});
  }
  for(const w of row.boards){assert.equal(pop(BigInt(w)),43);assert.equal(free(BigInt(w)),true);}
  console.log(JSON.stringify([c,row.rows.reduce((s,k)=>s+k.pairs,0),row.boards]));
 }
 function reverseBoard(word){
   let z=0n;
   for(let i=0;i<97;i++) if(word&(1n<<BigInt(i))) z|=1n<<BigInt(96-i);
   return z;
 }
 const accepted=new Set();
 for(const r of receipt.centres) for(const board of r.boards){
   accepted.add(board); accepted.add(String(reverseBoard(BigInt(board))));
 }
 assert.deepEqual([...accepted].sort(),[...receipt.reflectionClass.masks].sort());
 for(const board of accepted){
   const w=BigInt(board);
   assert.equal(pop(w),43);
   assert.equal(free(w),true);
   for(const i of receipt.reflectionClass.mandatory) assert.ok(w&(1n<<BigInt(i)));
 }
}
main();
