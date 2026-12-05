'use strict';
const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto');
const H=x=>crypto.createHash('sha256').update(x).digest('hex');
function supportSearch(formula) {
 const n=278,bit=Array.from({length:n},(_,i)=>1n<<BigInt(i));
 const pos=formula.filter(c=>c[0]>0).map(c=>c.map(x=>x-1));
 const mask=pos.map(c=>c.reduce((v,x)=>v|bit[x],0n));
 const pair=Array(n).fill(0n),pairs=Array.from({length:n},()=>[]),tr=Array(n*n).fill(0n),third=Array.from({length:n*n},()=>[]);
 let units=0n;for(const raw of formula.filter(c=>c[0]<0)){const v=raw.map(x=>-x-1);
 if(v.length===1){units|=bit[v[0]]}else if(v.length===2){
 const [a,b]=v;pair[a]|=bit[b];pair[b]|=bit[a];pairs[a].push(b);pairs[b].push(a)
 }else if(v.length===3){for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
 const k=v[i]*n+v[j],z=v[3-i-j];tr[k]|=bit[z];third[k].push(z)}}else throw Error("negative arity")}
 return function run(raw,guard){
 const all=(1n<<BigInt(guard.length))-1n,baseFail=Array(n).fill(all),rootR=[];
 const extra=Array.from({length:n},()=>Array(n).fill(all));let fb=units,red=0n;
 for(let i=0;i<guard.length;i++){const v=guard[i],s=1n<<BigInt(i);
 if(v<0){baseFail[-v-1]&=s;fb|=bit[-v-1]}else rootR.push([v-1,s])}
 for(const [v,s] of rootR){for(const o of pairs[v])baseFail[o]&=s;
 for(const [u,t] of rootR)if(u<v){for(const o of third[v*n+u])baseFail[o]&=(s|t)}
 for(let z=0;z<n;z++)for(const o of third[v*n+z])extra[z][o]&=s;
 if(fb&bit[v])throw Error("inconsistent initial guard");fb|=pair[v];for(const [u] of rootR)if(red&bit[u])fb|=tr[v*n+u];red|=bit[v]}
 const dyn=[],fullR=rootR.map(a=>a[0]);let needed=0n,cursor=0,conflicts=0;const failed=new Set();
 function branch(rm,b,dynamicBlue){
 const id=(raw[2*cursor]|(raw[2*cursor+1]<<8))-1;
 if(cursor>=raw.length/2||!pos[id]||mask[id]&rm)throw Error("invalid ordinal "+id+" at "+cursor);
 cursor++;let kids=0;for(const x of pos[id]){const bb=bit[x];
 if(b&bb){if(!(dynamicBlue&bb)){let loss=baseFail[x]&~needed;
 if(loss){for(const pr of dyn){loss&=extra[pr][x];if(!loss)break}needed|=loss}}
 }else{let db=dynamicBlue|pair[x],b2=b|pair[x];for(const pr of fullR)b2|=tr[x*n+pr];for(const pr of dyn)db|=tr[x*n+pr];
 fullR.push(x);dyn.push(x);branch(rm|bb,b2,db);dyn.pop();fullR.pop();b|=bb;dynamicBlue|=bb;kids++}}
 if(kids===0)conflicts++;}
 branch(red,fb,units);if(2*cursor!==raw.length)throw Error("unconsumed");
 return {nodes:cursor,conflicts,required:guard.filter((x,i)=>(needed&(1n<<BigInt(i)))!==0n),individually_removable:guard.filter((x,i)=>(needed&(1n<<BigInt(i)))===0n)}
 }
}
function independentOriginal(formula){const n=278,edge=formula.filter(c=>c.every(x=>x>0)).map(c=>c.map(x=>x-1)),bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),neg=formula.filter(c=>c.every(x=>x<0)),mask=edge.map(c=>c.reduce((m,v)=>m|bit[v],0n)),pair=Array(n).fill(0n),triple=Array(n*n).fill(0n);let unit=0n;for(let r of neg){let c=r.map(x=>-x-1);if(c.length==1)unit|=bit[c[0]];else if(c.length==2){pair[c[0]]|=bit[c[1]];pair[c[1]]|=bit[c[0]]}else{if(c.length!=3)throw Error("arity");for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)triple[c[i]*n+c[j]]|=bit[c[3-i-j]]}}
return function(raw,g){const words=raw.length/2;if(!Number.isInteger(words))throw Error("framing");let cursor=0,b=0,f=0,k=0,depth=0;const rs=[];function paint(bs,x){if(bs&bit[x])throw Error("illegal red");let y=bs|pair[x];for(let p of rs)y|=triple[x*n+p];return y}function visit(rm,bs){if(cursor>=words)throw Error("tree exhausted");const e=(raw[2*cursor]|raw[2*cursor+1]<<8)-1;cursor++;if(!edge[e]||(mask[e]&rm))throw Error("edge");let forks=0;depth=Math.max(depth,rs.length);for(let x of edge[e])if(!(bs&bit[x])){const bb=paint(bs,x);rs.push(x);visit(rm|bit[x],bb);rs.pop();bs|=bit[x];forks++}if(forks===0)k++;else if(forks===1)f++;else b++}
let blue=unit,red=0n;for(let x of g)if(x<0)blue|=bit[-x-1];for(let x of g)if(x>0){blue=paint(blue,x-1);rs.push(x-1);red|=bit[x-1]}const nr=rs.length;visit(red,blue);if(cursor!==words)throw Error("surplus tape");return{nodes:cursor,conflicts:k,forced:f,branch:b,maxdepth:depth-nr}}}
const [formula,roster,output,...inputs]=process.argv.slice(2);const ff=fs.readFileSync(formula),rr=fs.readFileSync(roster);if(H(ff)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||H(rr)!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612')throw Error('input');const db=ff.toString().trimEnd().split('\n').slice(1).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1));const roots=JSON.parse(rr),support=supportSearch(db),verify=independentOriginal(db);for(const path of inputs){const seed=Number(path.split('/').pop().split(/[-.]/)[0]),g=roots[seed],raw=zlib.gunzipSync(fs.readFileSync(path));const initial=support(raw,g),full=verify(raw,g);let keep=g.slice(),tests=0;const trace=[];function trial(rem){if(!rem.length)return;const picks=new Set(rem),candidate=keep.filter(v=>!picks.has(v));tests++;try{verify(raw,candidate);keep=candidate;trace.push({removed:rem});}catch(e){if(rem.length>1){const n=rem.length>>1;trial(rem.slice(0,n));trial(rem.slice(n));}}}trial(initial.individually_removable.sort((a,b)=>(a>0)-(b>0)));const final=verify(raw,keep);if(full.nodes!==final.nodes)throw Error('different framing');const row={id:seed,guard:g,strict_guard:keep,removed:g.filter(v=>!keep.includes(v)),source_raw_sha256:H(raw),formula_sha256:H(ff),roster_sha256:H(rr),full,final,trace,scope:'Complete original-ordinal source replay under reduced signed guard.'};fs.writeFileSync(output+'/'+seed+'.json',JSON.stringify(row,null,2)+'\n');console.log(seed,full.nodes,g.length,keep.length,JSON.stringify(row.removed));}
