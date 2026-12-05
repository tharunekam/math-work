'use strict';
const fs=require('node:fs'), zlib=require('node:zlib'), crypto=require('node:crypto'), path=require('node:path');
function oid(buf){return crypto.createHash('sha1').update("blob "+buf.length+"\0").update(buf).digest("hex");}
function requireIt(cond,reason){if(!cond)throw Error(reason);}
function member(archive,name){
 for(let k=0;k+512<=archive.length;){
   const head=archive.subarray(k,k+512);if(!head[0])break;
   const actual=head.subarray(0,100).toString('ascii').split('\0')[0];
   const size=parseInt(head.subarray(124,136).toString('ascii').split('\0')[0].trim(),8);
   if(actual===name)return archive.subarray(k+512,k+512+size);
   k+=512+Math.ceil(size/512)*512;
 }
 throw Error('missing archive member '+name);
}
function asLex13(raw,index){
 let out='';const base=index*36;
 for(let k=0;k<286;k++)out+=String(raw[base+(k>>3)]>>(k&7)&1);
 requireIt((raw[base+35]&192)===0,"nonzero end padding");
 return out;
}
function colex(n,word){
 const adj=new Map();let id=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)adj.set((a*n+b)*n+c,word[id++]==='1');
 let ans=0n,idx=0n;
 for(let c=2;c<n;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++,idx++)if(adj.get((a*n+b)*n+c))ans|=1n<<idx;
 return ans.toString();
}
function checkFamily(n, expectedEdges, word, sought, optimize) {
  const all=(1<<n)-1, links=Array.from({length:n},()=>new Uint16Array(n));
  const counts=new Uint8Array(all+1);
  for(let s=1;s<=all;s++)counts[s]=counts[s&(s-1)]+1;
  let ordinary=0,c=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++,c++){
    if(word[c]==='0')continue;
    if(word[c]!=='1')throw Error('nonbinary input');
    ordinary++;
    links[i][j]|=1<<k;links[i][k]|=1<<j;links[j][i]|=1<<k;links[j][k]|=1<<i;links[k][i]|=1<<j;links[k][j]|=1<<i;
  }
  if(ordinary!==expectedEdges||c!==word.length)throw Error('ordinary word size');
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const greater=all^((1<<(j+1))-1),edge=links[i][j]&greater;
    for(let r=edge;r;r&=r-1){const k=31-Math.clz32(r&-r);if(links[i][k]&links[j][k]&edge)throw Error('tetrahedron');}
  }
  const lo=x=>31-Math.clz32(x&-x),masks=[];
  for(let i=0;i<n;i++){
    const neigh=Array.from({length:n},(_,j)=>all&~((1<<j)|(1<<i)|links[i][j])), max=[];
    function bk(R,P,X){
      if(!(P|X)){max.push(R);return;}
      let top=-1,keep=0;
      for(let q=P|X;q;q&=q-1){let u=lo(q),v=counts[P&neigh[u]];if(v>top){top=v;keep=neigh[u];}}
      for(let q=P&~keep;q;q&=q-1){const u=lo(q),b=1<<u;bk(R|b,P&neigh[u],X&neigh[u]);P^=b;X|=b;}
    }
    bk(0,all^(1<<i),0);masks.push(max.sort((x,y)=>counts[y]-counts[x]||x-y));
  }
  const avail=Array.from({length:n},(_,i)=>all^(1<<i)), chosen=new Uint16Array(n);
  const memo=Array.from({length:n},()=>new Map());
  function restricted(i){
    const d=avail[i],cache=memo[i];let v=cache.get(d);if(v)return v;
    const options=[];let max=0,must=0;
    for(const whole of masks[i]){
      const m=whole&d;if(options.includes(m))continue;options.push(m);
      if(counts[m]>max){max=counts[m];must=m;}else if(counts[m]===max)must&=m;
    }
    options.sort((a,b)=>counts[b]-counts[a]||a-b);
    // Remove proper subsets. A completed optimum can always extend the current
    // outgoing row to a maximal allowed set by replacing opposite future arcs.
    const maximal=[];
    for(const m of options)if(!maximal.some(k=>(m&~k)===0))maximal.push(m);
    v={max,must,options:maximal};cache.set(d,v);return v;
  }
  let best=optimize?-1:sought-1, witness=null, nodes=0;
  function search(remaining,score){
    nodes++;
    if(!remaining){if(score>best){best=score;witness=Array.from(chosen);}return;}
    let bound=score, used=0;
    for(let x=remaining;x;x&=x-1)bound+=restricted(lo(x)).max;
    if(bound<=best)return;
    for(let x=remaining;x;x&=x-1){
      const i=lo(x),bi=1<<i;if(used&bi)continue;
      for(let z=restricted(i).must&(x&(x-1))&~used;z;z&=z-1){
        const j=lo(z);
        if(restricted(j).must&bi){used|=bi|(1<<j);break;}
      }
    }
    if(bound-counts[used]/2<=best)return;
    let root=-1,branch=Infinity,short=[];
    for(let x=remaining;x;x&=x-1){
      const i=lo(x),r=restricted(i),minimum=best+1-(bound-r.max),take=[];
      for(const s of r.options){if(counts[s]<minimum)break;take.push(s);if(take.length>branch)break;}
      if(!take.length)return;
      if(take.length<branch){root=i;short=take;branch=take.length;}
    }
    const rb=1<<root,left=remaining^rb;
    for(const s of short){
      let changed=0;
      for(let x=s&left;x;x&=x-1){const j=lo(x);if(avail[j]&rb){avail[j]^=rb;changed|=1<<j;}}
      chosen[root]=s;search(left,score+counts[s]);
      if(!optimize&&witness)return;
      for(let x=changed;x;x&=x-1)avail[lo(x)]|=rb;
    }
  }
  search(all,0);
  if(witness){
    let sum=0;for(let i=0;i<n;i++){let s=witness[i];sum+=counts[s];
      if(s>>i&1)throw Error("loop");
      for(let q=s;q;q&=q-1){const j=lo(q);if((witness[j]>>i&1)||(s&links[i][j]))throw Error("illegal witness");}}
    if(sum!==best)throw Error("witness count");
  }
  return {nodes,maximum:optimize?best:null,reached:!!witness,arcs:witness,local_relaxation:avail.map((_,i)=>masks[i].length?Math.max(...masks[i].map(s=>counts[s])):0).reduce((a,b)=>a+b,0)};
}
const input=process.argv[2]||'.', output=process.argv[3]||'replayed', all=process.argv.includes('--exact-all');
const A=fs.readFileSync(path.join(input,"order12.json.gz")),B=fs.readFileSync(path.join(input,"ordinary173-source.tar")),C=fs.readFileSync(path.join(input,"ordinary174.txt"));
requireIt(oid(A)==='a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4'&&oid(B)==='242efcc19fbba5e854758aaa7a0c65c9893f4fb3'&&oid(C)==='f5e08c85697be5f82cf867a77c0e66c370926f6a','original corpus mismatch');
const G=member(B,'verified13.masks.gz');
requireIt(oid(G)==='409a298abd63bf7dfa06f3998fe93bd09cc3bad0','compressed word corpus mismatch');
const r12=JSON.parse(zlib.gunzipSync(A)),packed=zlib.gunzipSync(G),r174=C.toString('utf8').trim().split(/\s+/);
requireIt(r12.s12e134.length===4881&&r12.s12e135.length===89&&r12.s12e136.length===4&&r12.s12e137.length===0&&packed.length===36*13577&&r174.length===138,'corpus cardinality');
fs.mkdirSync(output,{recursive:true});
const dat=[[12,134,4881,51,i=>r12.s12e134[i],all],[12,135,89,49,i=>r12.s12e135[i],true],
 [12,136,4,49,i=>r12.s12e136[i],true],[13,173,13577,59,i=>asLex13(packed,i),all],
 [13,174,138,57,i=>r174[i],true]];
const result=[];
for(const [n,E,count,target,get,exact] of dat){
 const rows=[],summary={n,E,count,target,exact,nodes:0,maxima:{},peak_nodes:0,peak_row:0};
 for(let i=0;i<count;i++){
   const word=get(i),r=checkFamily(n,E,word,target,exact);
   requireIt(exact?r.maximum<target:!r.reached,'refuted ceiling failed at '+i);
   if(r.nodes>summary.peak_nodes){summary.peak_nodes=r.nodes;summary.peak_row=i;}
   summary.nodes+=r.nodes;
   if(exact){
     summary.maxima[r.maximum]=(summary.maxima[r.maximum]||0)+1;
     rows.push([i,colex(n,word),r.maximum,r.arcs.join(','),r.nodes].join('\t'));
   }else rows.push([i,r.nodes].join('\t'));
 }
 fs.writeFileSync(path.join(output,'n'+n+'-e'+E+'.tsv'),rows.join('\n')+'\n');
 result.push(summary);
}
fs.writeFileSync(path.join(output,'summary.json'),JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify(result));
