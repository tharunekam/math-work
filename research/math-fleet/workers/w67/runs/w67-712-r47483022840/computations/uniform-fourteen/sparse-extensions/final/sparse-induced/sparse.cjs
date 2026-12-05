'use strict';
const fs=require('node:fs'),z=require('node:zlib'),crypto=require('node:crypto'),path=require('node:path');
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
function rowCapacities(n,word){
 let link=Array.from({length:n},()=>new Uint16Array(n));
 for(let a=0,t=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,t++)if(word[t]==='1')for(const [i,j,k]of[[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])link[i][j]|=1<<k;
 return link.map((r,i)=>{const memo=new Uint8Array(1<<n);function alpha(s){if(!s)return 0;if(memo[s])return memo[s];const bit=s&-s,j=31-Math.clz32(bit),t=s^bit;return memo[s]=Math.max(alpha(t),1+alpha(t&~r[j]));}return alpha(((1<<n)-1)^(1<<i));});
}
function possibleDegreeProfiles(n,e,cap,pMax,hMin=3){
 const k=14-n, lower=70-k*n-k*(k-1)/2,oldMissing=n*(n-1)*(n-2)/6-e,profiles=[];
 const maxDegree=5+Math.floor(Math.sqrt(12-2*hMin)),sorted=cap.slice().sort((a,b)=>b-a),prefix=[];
 function rec(i,prev,sum,F){
  if(i===n){if(sum<lower||sum>pMax||oldMissing-F>6||oldMissing<F)return;
    let inc=[];for(const a of prefix)for(let t=0;t<k;t++)inc.push(a+t);for(let j=0;j<k;j++)for(let t=0;t<13;t++)inc.push(t);
    inc.sort((a,b)=>a-b);const added=inc.slice(0,70-sum).reduce((a,b)=>a+b,0);
    if(F+added>146-Math.max(hMin,oldMissing-F))return;profiles.push(prefix.slice());return;
  }
  const max=Math.min(prev,sorted[i],maxDegree);
  if(sum+max*(n-i)<lower||sum>pMax)return;
  for(let x=max;x>=0;x--){prefix.push(x);rec(i+1,x,sum+x,F+x*(x-1)/2);prefix.pop();}
 }
 rec(0,maxDegree,0,0);return profiles;
}
function realizesProfile(n,word,profiles){
 const W=1<<n,full=W-1,pc=new Uint8Array(W),lo=x=>31-Math.clz32(x&-x),g=Array.from({length:n},()=>new Uint16Array(n));
 for(let s=1;s<W;s++)pc[s]=1+pc[s&(s-1)];
 for(let a=0,t=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,t++)if(word[t]==='1')
  for(const [i,j,k]of[[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])g[i][j]|=1<<k;
 const memo=Array.from({length:n},()=>new Uint32Array(W)),allowed=Array.from({length:n},(_,i)=>full^(1<<i));
 function opt(i,s){if(!s)return 0;if(memo[i][s])return memo[i][s];const j=lo(s),t=s&(s-1);
  const unless=opt(i,t),withV=opt(i,t&~g[i][j])+W+(1<<j);return memo[i][s]=((unless>>n)>=(withV>>n)?unless:withV);}
 let nodes=0;
 function visit(){
  nodes++;const rows=allowed.map((s,i)=>opt(i,s)),caps=rows.map(v=>v>>n),sort=caps.slice().sort((a,b)=>b-a);
  const ok=profiles.find(pr=>pr.every((v,i)=>v<=sort[i]));if(!ok)return null;
  let a=-1,b=-1,prio=-1;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if((rows[i]>>j&1)&&(rows[j]>>i&1)){
   const benefit=100*((caps[i]-(opt(i,allowed[i]^(1<<j))>>n))+(caps[j]-(opt(j,allowed[j]^(1<<i))>>n)))+pc[g[i][j]&allowed[i]]+pc[g[j][i]&allowed[j]];
   if(benefit>prio){prio=benefit;a=i;b=j;}
  }
  if(a<0)return ok;
  allowed[a]^=1<<b;const l=visit();allowed[a]^=1<<b;if(l)return l;allowed[b]^=1<<a;const r=visit();allowed[b]^=1<<a;return r;
 }const profile=visit();return {nodes,profile};
}
function auditSparse(rosters,hMin) {
 const memo=new Map(),logs=[],summaries=[];
 for(const [n,e,words] of rosters){
  let raw=0,totalNodes=0,positive=0,maximumRowBound=0;
  for(let i=0;i<words.length;i++){
   const w=words[i],maxArcs=checkFamily(n,e,w,0,true).maximum,caps=rowCapacities(n,w);
   maximumRowBound=Math.max(maximumRowBound,...caps);
   const key=[n,e,maxArcs,caps.slice().sort((a,b)=>b-a).join(',')].join('/');
   if(!memo.has(key))memo.set(key,possibleDegreeProfiles(n,e,caps,maxArcs,hMin));
   const profiles=memo.get(key);let r={nodes:0,profile:null};
   if(profiles.length){raw++;r=realizesProfile(n,w,profiles);totalNodes+=r.nodes;if(r.profile)positive++;}
   logs.push([n,e,i,maxArcs,caps.join(','),profiles.length,r.nodes,r.profile?r.profile.join(','):'-'].join('\t'));
  }
  summaries.push({n,e,rows:words.length,cap_candidates:raw,opposite_nodes:totalNodes,possible:positive,maximum_row_cap:maximumRowBound});
 }return {summary:summaries,trace:logs.join('\n')+'\n'};
}
const root=process.argv[2]||'.',get=n=>fs.readFileSync(path.join(root,n));
function loadRoster(name,expected){const b=get(name);if(crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==expected)throw Error('roster digest');return JSON.parse(z.gunzipSync(b));}
const a=loadRoster('order11.json.gz','1be94bd44a2c213b441ecca0fce9752245056c2d'),b=loadRoster('order12.json.gz','a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4');
const r=auditSparse([[11,101,a.s11e101],[11,102,a.s11e102],[12,134,b.s12e134],[12,135,b.s12e135],[12,136,b.s12e136]],0);
if(r.trace!==z.gunzipSync(get('per-parent.tsv.gz')).toString('utf8')||JSON.stringify(r.summary)!==JSON.stringify(JSON.parse(get('summary.json')))||r.summary.some(x=>x.possible))throw Error('replay disagrees');console.log(JSON.stringify(r.summary));
