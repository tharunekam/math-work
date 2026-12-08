import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

if (!process.argv[2]) throw Error('usage: node replay.mjs PATH_TO_W402_WORKER');
const base = pathToFileURL(resolve(process.argv[2], 'longest-path/complete') + '/');

const {verifyDirect} = await import(new URL('direct/verify.mjs', base));
const {unpackWire} = await import(new URL('direct/packed/wire.mjs', base));
const {expandBank} = await import(new URL('direct/packed/permutations.mjs', base));
// Independent fixed-stride board interpreter. The reference checker supplies
// the forward event order and its original row labels; the stack and every
// child below are reconstructed only from packed adjacency/mark integers.
export function verifyFused(order,wire,bank,walk) {
 const full=Array.from({length:22},(_,k)=>(1<<k)-1);
 const covers=full.map((row,n)=>{let m=0n;for(let j=0;j<n;j++)m|=BigInt(row)<<BigInt(22*j);return m;});
 const addr=(u,v)=>1n<<BigInt(22*u+v);
 const add=(bits,u,v)=>bits|addr(u,v)|addr(v,u);
 const pop=x=>{let k=0;while(x){k++;x&=x-1;}return k;};
 let start=0n;for(let i=1;i<order;i++)start=add(start,i-1,i);
 const todo=[{n:order,edges:start,marks:0}],score={order,identity:0,sparse:0,stages:0,maskChecks:0,dfs:0,finishedRows:0,nodes:0,oldEdges:0,freshEdges:0,marks:0,copies:0,stack:1,scans:0};
 function expect(rows,marked) {
   const b=todo.pop();if(!b || b.n!==rows.length || b.marks!==marked)throw Error('board labels or marks differ');
   let reconstructed=0n;for(let i=0;i<b.n;i++)reconstructed|=BigInt(rows[i])<<BigInt(22*i);
   if(b.edges!==reconstructed || (b.edges&covers[b.n])!==b.edges)throw Error('fixed-stride adjacency differs');
   score.nodes++;return b;
 }
 function reuse(i,j,old,sm,current,marks,image){
   const target=expect(current,marks), source=old.reduce((a,r,k)=>a|(BigInt(r)<<BigInt(22*k)),0n);
   if(old.length<=target.n && (source&target.edges)===source && (sm&marks)===sm)score.identity++;
   else {
     score.sparse++;let assigned=0;
     for(let v=0;v<old.length;v++) {
       const label=image[v];
       if(label<0 || label>=target.n || (assigned&(1<<label)) || ((sm&(1<<v))&&!(marks&(1<<label))))throw Error('invalid mapped vertex');
       assigned|=1<<label;
       let remaining=Number((source>>BigInt(22*v))&BigInt((1<<old.length)-1));
       for(let fuel=22;fuel>0&&remaining;fuel--){
         const neighbor=31-Math.clz32(remaining);
         if(!(target.edges&addr(label,image[neighbor])))throw Error('invalid mapped edge');
         remaining^=1<<neighbor;
       }
       if(remaining)throw Error('unfinished source row');
     }
   }
   score.copies++;
 }
 function pivot(i,u,current,marked,paths){
   const b=expect(current,marked),n=b.n;
   const rows=Array.from({length:n},(_,j)=>Number((b.edges>>BigInt(22*j)) & 4194303n));
   const deg=rows.map(pop);let high=0,touch=0,nearHigh=0;
   for(let j=0;j<n;j++){if(deg[j]>=4){high|=1<<j;nearHigh|=rows[j];}if(marked&(1<<j))touch|=rows[j];}
   let ends=0;for(const p of paths)ends|=(1<<p[0])|(1<<p[order-1]);
   const eligible=((1<<n)-1)&~(rows[u]|(1<<u));
   let active=eligible;
   for(let v=0;v<n;v++){
     if(((marked&(1<<v))&&deg[v]>=2)||(deg[v]>=3&&((touch|nearHigh)&(1<<v))))active&=~(1<<v);
     if((u>=order&&(ends&(1<<v))) || (v>=order&&(ends&(1<<u))))active&=~(1<<v);
   }
   function sweep(left,v,used,live){
     score.dfs++;
     if(!left)return live&~(1<<v);
     if((live&used)===live)return live;
     if(left===2){
       score.pairGroups=(score.pairGroups??0)+1;
       let joined=0;
       for(let x=rows[v];x;x&=x-1){
         score.pairRowTests=(score.pairRowTests??0)+1;
         const bit=x&-x;
         if(!(used&bit)){
           const w=31-Math.clz32(bit);
           joined|=rows[w] ^ (rows[w]&bit);
           score.pairOrs=(score.pairOrs??0)+1;
         }
       }
       return (live^(live&joined)) | (live&used);
     }
     if(left===1){score.finishedRows++;return (live^(live&rows[v]))|(live&used);}
     for(let x=rows[v]&~used;x&&live;x&=x-1){const bit=x&-x;live=sweep(left-1,31-Math.clz32(bit),used|bit,live);}
     return live;
   }
   function reaches(here,goal,left,used){
     if(left===0)return here===goal;
     if(here===goal)return false;
     for(let v=n-1;v>=0;v--)if((rows[here]&(1<<v))&&!(used&(1<<v))&&reaches(v,goal,left-1,used|(1<<v)))return true;
     return false;
   }
   score.scans+=pop(active);
   for(const d of [3,7,15])if(d<n){
     score.stages++;
     const before=active;active=sweep(d,u,1<<u,active);
     for(let v=0;v<n;v++)if(before&(1<<v)){
        score.maskChecks++;
        const removed=!(active&(1<<v));
        if(removed!==reaches(v,u,d,1<<v))throw Error('individual endpoint sweep changed');
     }
   }
   const kids=[];
   if(deg[u]===2 && pop(marked)<2 && !(rows[u]&(marked|high))){kids.push({...b,marks:marked|(1<<u)});score.marks++;}
   for(let x=active;x;x&=x-1){kids.push({...b,edges:add(b.edges,u,31-Math.clz32(x&-x))});score.oldEdges++;}
   if(n<21&&!(ends&(1<<u))){
      kids.push({n:n+1,edges:add(b.edges&covers[n],u,n),marks:b.marks&full[n]});score.freshEdges++;}
   for(let j=kids.length-1;j>=0;j--)todo.push(kids[j]);
   score.stack=Math.max(score.stack,todo.length);
 }
 const original=walk(order,wire,bank,{reuse,pivot});
 if(todo.length || original.nodes!==score.nodes || original.embeddings!==score.copies || original.cycle_queries!==score.scans ||
   score.nodes!==1+score.marks+score.oldEdges+score.freshEdges)throw Error('packed forest traversal mismatch');
 return score;
}

const orders=[];for(let n=3;n<=21;n++){
 const p=JSON.parse(readFileSync(new URL('direct/packed/order'+String(n).padStart(2,'0')+'.json',base)));
 const original=verifyFused(n,unpackWire(Buffer.from(p.wire,'base64')),expandBank(n,Buffer.from(p.bank,'base64')),verifyDirect);
 orders.push(original);
}
const expected=JSON.parse(readFileSync(new URL('stream/numeric/cache/fixed/accelerated/replay.json',base)));for (let i=0;i<orders.length;i++) for (const key of Object.keys(expected.orders[i])) if(!['dfs','finishedRows'].includes(key)&&orders[i][key]!==expected.orders[i][key])throw Error('changed '+key);
console.log(JSON.stringify(orders,null,2));
